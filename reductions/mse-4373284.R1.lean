import OMAStatements.S_mse_4373284

/-!
The original discussion identifies the 4p case with Oppermann's conjecture.
A scaled window for 2p or 3p also follows whenever it contains all the integers
of an open Oppermann half-interval. The two remaining hypotheses are
restricted to windows above 100 without such a half-interval.
-/

namespace OMA.R_mse_4373284_R1

/-- Oppermann's conjecture, in the form of the pinned statement. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m →
    (∃ p ∈ Finset.Ioo (m * (m - 1)) (m ^ 2), p.Prime) ∧
    (∃ p ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), p.Prime)

/-- Primes in the remaining windows for the multiplier 2. -/
def H2 : Prop := ∀ n : ℕ, 100 < n →
    (¬ ∃ m : ℕ, 2 ≤ m ∧
      ((n ^ 2 / 2 ≤ m * (m - 1) ∧ m ^ 2 ≤ ((n + 1) ^ 2 - 1) / 2 + 1) ∨
       (n ^ 2 / 2 ≤ m ^ 2 ∧ m * (m + 1) ≤ ((n + 1) ^ 2 - 1) / 2 + 1))) →
      ∃ p : ℕ, p.Prime ∧ n ^ 2 < 2 * p ∧ 2 * p < (n + 1) ^ 2

/-- Primes in the remaining windows for the multiplier 3. -/
def H3 : Prop := ∀ n : ℕ, 100 < n →
    (¬ ∃ m : ℕ, 2 ≤ m ∧
      ((n ^ 2 / 3 ≤ m * (m - 1) ∧ m ^ 2 ≤ ((n + 1) ^ 2 - 1) / 3 + 1) ∨
       (n ^ 2 / 3 ≤ m ^ 2 ∧ m * (m + 1) ≤ ((n + 1) ^ 2 - 1) / 3 + 1))) →
      ∃ p : ℕ, p.Prime ∧ n ^ 2 < 3 * p ∧ 3 * p < (n + 1) ^ 2

/-- The exact multiplier-4 case is equivalent to Oppermann's conjecture. -/
theorem four_iff_oppermann :
    (∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < 4 * p ∧ 4 * p < (n + 1) ^ 2) ↔ H1 := by
  constructor
  · intro h x hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    obtain ⟨p, hp, hlo, hhi⟩ := h (2 * m + 1) (by omega)
    obtain ⟨q, hq, hqlo, hqhi⟩ := h (2 * (m + 1)) (by omega)
    constructor
    · refine ⟨p, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hp⟩
      · simp only [Nat.succ_sub_one]
        nlinarith
      · nlinarith
    · refine ⟨q, Finset.mem_Ioo.mpr ⟨by nlinarith, ?_⟩, hq⟩
      have htop : (2 * (m + 1) + 1) ^ 2 = 4 * ((m + 1) * (m + 2)) + 1 := by ring
      rw [htop] at hqhi
      refine lt_of_le_of_ne (show q ≤ (m + 1) * (m + 2) by omega) ?_
      intro he
      exact Nat.not_prime_mul (by omega) (by omega) (he ▸ hq)
  · intro h n hn
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · by_cases hm : m = 1
      · subst m
        exact ⟨2, by decide, by decide, by decide⟩
      obtain ⟨p, hp, hp'⟩ := (h m (by omega)).2
      have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hp
      exact ⟨p, hp', by nlinarith, by nlinarith⟩
    · obtain ⟨p, hp, hp'⟩ := (h (m + 1) (by omega)).1
      have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hp
      rw [Nat.add_sub_cancel] at hlo
      have hgap : 4 * ((m + 1) * m) + 1 < 4 * p := by omega
      exact ⟨p, hp', by nlinarith, by nlinarith⟩

private theorem scale_bounds {n j p : ℕ} (hj : 0 < j) (hlo : n ^ 2 / j < p)
    (hhi : p ≤ ((n + 1) ^ 2 - 1) / j) :
    n ^ 2 < j * p ∧ j * p < (n + 1) ^ 2 := by
  constructor
  · simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hj).mp hlo
  · have h := (Nat.le_div_iff_mul_le hj).mp hhi
    rw [Nat.mul_comm] at h
    exact h.trans_lt (Nat.sub_lt (by positivity) (by decide))

private theorem prime_of_containment {n j : ℕ} (hop : H1) (hj : 0 < j)
    (h : ∃ m : ℕ, 2 ≤ m ∧
      ((n ^ 2 / j ≤ m * (m - 1) ∧ m ^ 2 ≤ ((n + 1) ^ 2 - 1) / j + 1) ∨
       (n ^ 2 / j ≤ m ^ 2 ∧ m * (m + 1) ≤ ((n + 1) ^ 2 - 1) / j + 1))) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < j * p ∧ j * p < (n + 1) ^ 2 := by
  obtain ⟨m, hm, left | right⟩ := h
  · obtain ⟨p, hpm, hp⟩ := (hop m hm).1
    have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hpm
    exact ⟨p, hp, scale_bounds hj (left.1.trans_lt hlo) (by omega)⟩
  · obtain ⟨p, hpm, hp⟩ := (hop m hm).2
    have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hpm
    exact ⟨p, hp, scale_bounds hj (right.1.trans_lt hlo) (by omega)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_witness (n j : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 100)
    (hj : 2 ≤ j) (hj' : j ≤ 3) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < j * p ∧ j * p < (n + 1) ^ 2 := by
  -- The offsets from n^2 / j are indexed by n - 2.
  let two : List ℕ :=
    [1, 1, 3, 1, 1, 5, 5, 1, 3, 1, 1, 5, 3, 1, 3, 5, 1, 1, 11, 3,
     9, 5, 5, 1, 9, 3, 5, 1, 7, 7, 9, 3, 9, 1, 5, 7, 5, 1, 9, 13,
     1, 5, 3, 1, 3, 5, 1, 1, 9, 1, 9, 5, 1, 11, 3, 3, 11, 1, 1, 1,
     9, 3, 5, 1, 1, 7, 21, 1, 9, 1, 1, 7, 3, 7, 9, 5, 7, 1, 3, 19,
     9, 5, 1, 1, 3, 9, 5, 7, 1, 13, 9, 3, 3, 1, 13, 17, 11, 3, 3]
  let three : List ℕ :=
    [1, 2, 2, 3, 1, 1, 2, 2, 4, 1, 5, 3, 2, 4, 4, 1, 1, 7, 4, 2,
     2, 3, 1, 3, 2, 8, 2, 1, 7, 11, 6, 4, 4, 1, 1, 1, 6, 2, 8, 3,
     5, 1, 2, 2, 4, 3, 1, 9, 6, 10, 6, 1, 5, 1, 4, 4, 2, 3, 1, 9,
     2, 4, 2, 1, 1, 3, 2, 10, 4, 13, 5, 1, 6, 2, 6, 3, 1, 1, 4, 16,
     2, 1, 5, 3, 2, 8, 10, 7, 7, 7, 12, 4, 8, 3, 7, 1, 2, 4, 10]
  let d := (if j = 2 then two else three)[n - 2]?.getD 0
  refine ⟨n ^ 2 / j + d, ?_⟩
  dsimp only [d, two, three]
  clear d two three
  interval_cases j <;> interval_cases n <;> norm_num

private theorem prime_for_multiplier {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ 3) (hop : H1)
    (hlarge : ∀ n : ℕ, 100 < n →
      (¬ ∃ m : ℕ, 2 ≤ m ∧
        ((n ^ 2 / j ≤ m * (m - 1) ∧ m ^ 2 ≤ ((n + 1) ^ 2 - 1) / j + 1) ∨
         (n ^ 2 / j ≤ m ^ 2 ∧ m * (m + 1) ≤ ((n + 1) ^ 2 - 1) / j + 1))) →
        ∃ p : ℕ, p.Prime ∧ n ^ 2 < j * p ∧ j * p < (n + 1) ^ 2)
    (n : ℕ) (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < j * p ∧ j * p < (n + 1) ^ 2 := by
  by_cases h : n ≤ 100
  · exact small_witness n j hn h hj hj'
  · exact Classical.byCases (prime_of_containment hop (by omega)) (hlarge n (by omega))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_4373284.main := by
  intro hop htwo hthree n hn j hj hj'
  interval_cases j
  · obtain ⟨p, hm, hp⟩ := (hop (n + 1) (by omega)).1
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hm
    rw [Nat.add_sub_cancel] at hlo
    exact ⟨p, hp, by nlinarith, by simpa using hhi⟩
  · exact prime_for_multiplier (by decide) (by decide) hop htwo n hn
  · exact prime_for_multiplier (by decide) (by decide) hop hthree n hn
  · exact four_iff_oppermann.mpr hop n hn

theorem main_iff : (type_of% @OMA.S_mse_4373284.main) ↔ H1 ∧ H2 ∧ H3 := by
  constructor
  · intro h
    exact ⟨four_iff_oppermann.mp (fun n hn => h n hn 4 (by decide) (by decide)),
      fun n hn _ => h n (by omega) 2 (by decide) (by decide),
      fun n hn _ => h n (by omega) 3 (by decide) (by decide)⟩
  · rintro ⟨h1, h2, h3⟩
    exact main h1 h2 h3

end OMA.R_mse_4373284_R1
