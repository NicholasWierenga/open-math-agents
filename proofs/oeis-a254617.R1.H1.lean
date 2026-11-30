import OMAReductions.R_oeis_a254617_R1

/-!
For fixed y and z there is at most one triangular index x. The formula
(sqrt (8s+1)-1)/2 recovers it from s = m-P(y)-Q(z). The two pentagonal
indices are bounded by sqrt(m). The resulting finite counts are checked
by the Lean kernel for a witness at each of the first 100 target counts.
-/

namespace A254617Finite

open Finset OMA.S_oeis_a254617

private def tri (x : ℕ) := x*(x+1)/2
private def plus (y : ℕ) := y*(3*y+1)/2
private def minus (z : ℕ) := z*(3*z-1)/2
private def untri (s : ℕ) := ((8*s+1).sqrt-1)/2

private theorem left_inverse (x : ℕ) : untri (tri x) = x := by
  have ex : tri x * 2 = x*(x+1) := Nat.div_mul_cancel (Nat.even_mul_succ_self x).two_dvd
  have hs : 8*tri x+1 = (2*x+1)*(2*x+1) := by nlinarith
  rw [untri, hs, Nat.sqrt_eq]
  omega

private theorem tri_ge (x : ℕ) : x ≤ tri x := by
  by_cases hx : x = 0
  · simp [hx,tri]
  · exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      (Nat.mul_le_mul_left x (by omega))

private theorem plus_ge (y : ℕ) : y*y ≤ plus y := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left y (by omega)

private theorem minus_ge (z : ℕ) : z*z ≤ minus z := by
  by_cases hz : z = 0
  · simp [hz,minus]
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left z (by omega)

private def oldSet (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (m+1) ×ˢ range (m+1) ×ˢ range (m+1)).filter
    (fun p => tri p.1 + plus p.2.1 + minus p.2.2 = m))

private def pairSet (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range (m.sqrt+1) ×ˢ range (m.sqrt+1)).filter
    (fun p => plus p.1 + minus p.2 ≤ m ∧
      tri (untri (m-(plus p.1+minus p.2))) = m-(plus p.1+minus p.2)))

private theorem mem_old {m x y z : ℕ} :
    (x,y,z) ∈ oldSet m ↔ x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ tri x + plus y + minus z = m := by
  simp only [oldSet, mem_filter, mem_product, mem_range, Nat.lt_succ_iff]
  tauto

private theorem mem_pair {m y z : ℕ} :
    (y,z) ∈ pairSet m ↔ y ≤ m.sqrt ∧ z ≤ m.sqrt ∧ plus y + minus z ≤ m ∧
      tri (untri (m-(plus y+minus z))) = m-(plus y+minus z) := by
  simp only [pairSet,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
  tauto

private def fastCount (m : ℕ) : ℕ := (pairSet m).card

private theorem exact_count (m : ℕ) : r m = fastCount m := by
  change (oldSet m).card = (pairSet m).card
  refine Finset.card_bij'
    (fun p _ => p.2)
    (fun p _ => (untri (m-(plus p.1+minus p.2)),p)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ h
    obtain ⟨_,_,_,hs⟩ := mem_old.mp h
    have he : m-(plus y+minus z) = tri x := by omega
    have hy : y * y ≤ m := (plus_ge y).trans (by omega)
    have hz : z * z ≤ m := (minus_ge z).trans (by omega)
    exact (mem_pair (m := m)).mpr
      ⟨Nat.le_sqrt.mpr hy, Nat.le_sqrt.mpr hz, by omega, by rw [he,left_inverse]⟩
  · rintro ⟨y,z⟩ h
    obtain ⟨hy,hz,hs,hw⟩ := mem_pair.mp h
    apply mem_old.mpr
    refine ⟨(tri_ge _).trans (hw.trans_le (Nat.sub_le _ _)),
      hy.trans (Nat.sqrt_le_self _), hz.trans (Nat.sqrt_le_self _), ?_⟩
    change tri (untri (m-(plus y+minus z))) + plus y + minus z = m
    rw [hw]
    omega
  · rintro ⟨x,y,z⟩ h
    have hs := (mem_old.mp h).2.2.2
    have he : m-(plus y+minus z) = tri x := by omega
    change (untri (m-(plus y+minus z)), y,z) = (x,y,z)
    rw [he,left_inverse]
  · intro p hp
    rfl

end A254617Finite

open A254617Finite

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a254617_R1.H1 := by
  intro n hn hn0
  interval_cases n
  · exact ⟨49, by decide, (exact_count 49).trans (by decide +kernel)⟩
  · exact ⟨1, by decide, (exact_count 1).trans (by decide +kernel)⟩
  · exact ⟨3, by decide, (exact_count 3).trans (by decide +kernel)⟩
  · exact ⟨20, by decide, (exact_count 20).trans (by decide +kernel)⟩
  · exact ⟨8, by decide, (exact_count 8).trans (by decide +kernel)⟩
  · exact ⟨15, by decide, (exact_count 15).trans (by decide +kernel)⟩
  · exact ⟨30, by decide, (exact_count 30).trans (by decide +kernel)⟩
  · exact ⟨22, by decide, (exact_count 22).trans (by decide +kernel)⟩
  · exact ⟨58, by decide, (exact_count 58).trans (by decide +kernel)⟩
  · exact ⟨48, by decide, (exact_count 48).trans (by decide +kernel)⟩
  · exact ⟨93, by decide, (exact_count 93).trans (by decide +kernel)⟩
  · exact ⟨78, by decide, (exact_count 78).trans (by decide +kernel)⟩
  · exact ⟨92, by decide, (exact_count 92).trans (by decide +kernel)⟩
  · exact ⟨148, by decide, (exact_count 148).trans (by decide +kernel)⟩
  · exact ⟨113, by decide, (exact_count 113).trans (by decide +kernel)⟩
  · exact ⟨127, by decide, (exact_count 127).trans (by decide +kernel)⟩
  · exact ⟨155, by decide, (exact_count 155).trans (by decide +kernel)⟩
  · exact ⟨198, by decide, (exact_count 198).trans (by decide +kernel)⟩
  · exact ⟨197, by decide, (exact_count 197).trans (by decide +kernel)⟩
  · exact ⟨323, by decide, (exact_count 323).trans (by decide +kernel)⟩
  · exact ⟨268, by decide, (exact_count 268).trans (by decide +kernel)⟩
  · exact ⟨272, by decide, (exact_count 272).trans (by decide +kernel)⟩
  · exact ⟨288, by decide, (exact_count 288).trans (by decide +kernel)⟩
  · exact ⟨345, by decide, (exact_count 345).trans (by decide +kernel)⟩
  · exact ⟨358, by decide, (exact_count 358).trans (by decide +kernel)⟩
  · exact ⟨338, by decide, (exact_count 338).trans (by decide +kernel)⟩
  · exact ⟨555, by decide, (exact_count 555).trans (by decide +kernel)⟩
  · exact ⟨568, by decide, (exact_count 568).trans (by decide +kernel)⟩
  · exact ⟨443, by decide, (exact_count 443).trans (by decide +kernel)⟩
  · exact ⟨498, by decide, (exact_count 498).trans (by decide +kernel)⟩
  · exact ⟨612, by decide, (exact_count 612).trans (by decide +kernel)⟩
  · exact ⟨547, by decide, (exact_count 547).trans (by decide +kernel)⟩
  · exact ⟨653, by decide, (exact_count 653).trans (by decide +kernel)⟩
  · exact ⟨730, by decide, (exact_count 730).trans (by decide +kernel)⟩
  · exact ⟨708, by decide, (exact_count 708).trans (by decide +kernel)⟩
  · exact ⟨687, by decide, (exact_count 687).trans (by decide +kernel)⟩
  · exact ⟨722, by decide, (exact_count 722).trans (by decide +kernel)⟩
  · exact ⟨778, by decide, (exact_count 778).trans (by decide +kernel)⟩
  · exact ⟨1002, by decide, (exact_count 1002).trans (by decide +kernel)⟩
  · exact ⟨897, by decide, (exact_count 897).trans (by decide +kernel)⟩
  · exact ⟨1107, by decide, (exact_count 1107).trans (by decide +kernel)⟩
  · exact ⟨1030, by decide, (exact_count 1030).trans (by decide +kernel)⟩
  · exact ⟨1112, by decide, (exact_count 1112).trans (by decide +kernel)⟩
  · exact ⟨1205, by decide, (exact_count 1205).trans (by decide +kernel)⟩
  · exact ⟨1535, by decide, (exact_count 1535).trans (by decide +kernel)⟩
  · exact ⟨1343, by decide, (exact_count 1343).trans (by decide +kernel)⟩
  · exact ⟨1458, by decide, (exact_count 1458).trans (by decide +kernel)⟩
  · exact ⟨1093, by decide, (exact_count 1093).trans (by decide +kernel)⟩
  · exact ⟨1203, by decide, (exact_count 1203).trans (by decide +kernel)⟩
  · exact ⟨1588, by decide, (exact_count 1588).trans (by decide +kernel)⟩
  · exact ⟨1548, by decide, (exact_count 1548).trans (by decide +kernel)⟩
  · exact ⟨1822, by decide, (exact_count 1822).trans (by decide +kernel)⟩
  · exact ⟨1623, by decide, (exact_count 1623).trans (by decide +kernel)⟩
  · exact ⟨2162, by decide, (exact_count 2162).trans (by decide +kernel)⟩
  · exact ⟨2208, by decide, (exact_count 2208).trans (by decide +kernel)⟩
  · exact ⟨1577, by decide, (exact_count 1577).trans (by decide +kernel)⟩
  · exact ⟨1497, by decide, (exact_count 1497).trans (by decide +kernel)⟩
  · exact ⟨1948, by decide, (exact_count 1948).trans (by decide +kernel)⟩
  · exact ⟨2228, by decide, (exact_count 2228).trans (by decide +kernel)⟩
  · exact ⟨2473, by decide, (exact_count 2473).trans (by decide +kernel)⟩
  · exact ⟨2207, by decide, (exact_count 2207).trans (by decide +kernel)⟩
  · exact ⟨2193, by decide, (exact_count 2193).trans (by decide +kernel)⟩
  · exact ⟨2302, by decide, (exact_count 2302).trans (by decide +kernel)⟩
  · exact ⟨2017, by decide, (exact_count 2017).trans (by decide +kernel)⟩
  · exact ⟨2283, by decide, (exact_count 2283).trans (by decide +kernel)⟩
  · exact ⟨2087, by decide, (exact_count 2087).trans (by decide +kernel)⟩
  · exact ⟨2542, by decide, (exact_count 2542).trans (by decide +kernel)⟩
  · exact ⟨2708, by decide, (exact_count 2708).trans (by decide +kernel)⟩
  · exact ⟨2438, by decide, (exact_count 2438).trans (by decide +kernel)⟩
  · exact ⟨2512, by decide, (exact_count 2512).trans (by decide +kernel)⟩
  · exact ⟨3282, by decide, (exact_count 3282).trans (by decide +kernel)⟩
  · exact ⟨3733, by decide, (exact_count 3733).trans (by decide +kernel)⟩
  · exact ⟨3348, by decide, (exact_count 3348).trans (by decide +kernel)⟩
  · exact ⟨2967, by decide, (exact_count 2967).trans (by decide +kernel)⟩
  · exact ⟨3417, by decide, (exact_count 3417).trans (by decide +kernel)⟩
  · exact ⟨2988, by decide, (exact_count 2988).trans (by decide +kernel)⟩
  · exact ⟨3018, by decide, (exact_count 3018).trans (by decide +kernel)⟩
  · exact ⟨3257, by decide, (exact_count 3257).trans (by decide +kernel)⟩
  · exact ⟨4005, by decide, (exact_count 4005).trans (by decide +kernel)⟩
  · exact ⟨3513, by decide, (exact_count 3513).trans (by decide +kernel)⟩
  · exact ⟨3732, by decide, (exact_count 3732).trans (by decide +kernel)⟩
  · exact ⟨3373, by decide, (exact_count 3373).trans (by decide +kernel)⟩
  · exact ⟨3473, by decide, (exact_count 3473).trans (by decide +kernel)⟩
  · exact ⟨4357, by decide, (exact_count 4357).trans (by decide +kernel)⟩
  · exact ⟨3667, by decide, (exact_count 3667).trans (by decide +kernel)⟩
  · exact ⟨4223, by decide, (exact_count 4223).trans (by decide +kernel)⟩
  · exact ⟨4192, by decide, (exact_count 4192).trans (by decide +kernel)⟩
  · exact ⟨5228, by decide, (exact_count 5228).trans (by decide +kernel)⟩
  · exact ⟨4122, by decide, (exact_count 4122).trans (by decide +kernel)⟩
  · exact ⟨4397, by decide, (exact_count 4397).trans (by decide +kernel)⟩
  · exact ⟨4318, by decide, (exact_count 4318).trans (by decide +kernel)⟩
  · exact ⟨4682, by decide, (exact_count 4682).trans (by decide +kernel)⟩
  · exact ⟨4747, by decide, (exact_count 4747).trans (by decide +kernel)⟩
  · exact ⟨5438, by decide, (exact_count 5438).trans (by decide +kernel)⟩
  · exact ⟨5088, by decide, (exact_count 5088).trans (by decide +kernel)⟩
  · exact ⟨5097, by decide, (exact_count 5097).trans (by decide +kernel)⟩
  · exact ⟨4943, by decide, (exact_count 4943).trans (by decide +kernel)⟩
  · exact ⟨5662, by decide, (exact_count 5662).trans (by decide +kernel)⟩
  · exact ⟨5237, by decide, (exact_count 5237).trans (by decide +kernel)⟩
  · exact ⟨5077, by decide, (exact_count 5077).trans (by decide +kernel)⟩
