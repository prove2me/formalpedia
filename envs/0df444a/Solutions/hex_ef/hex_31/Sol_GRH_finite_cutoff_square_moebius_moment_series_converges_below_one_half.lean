-- Prove2me | solution 1 for GRH.finite_cutoff_square_moebius_moment_series_converges_below_one_half
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T02:37:15.043076+00:00
-- url     : https://prove2.me/submissions/64e0a1fa-db1e-428c-97bb-2209ee9e2e2a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_99.hex_d3.Thm_GRH_finite_cutoff_square_moebius_moment_series_above_logarithmic_floor
import Theorems.hex_8b.hex_97.Thm_GRH_centered_bilinear_log_moments_have_cubic_factorial_growth
import Theorems.hex_f4.hex_d6.Thm_GRH_all_logarithmic_orders_for_centered_bilinear_and_rational_sums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open GRH.LogMoments

private noncomputable def cutoff (k : ℕ) : ℕ :=
  ⌊Real.exp (((k : ℝ) + 1) ^ 3)⌋₊ + 1

private noncomputable def aboveFloor (q : ℕ) [NeZero q] (a : ZMod q) (k : ℕ)
    (n : Fin (cutoff k)) : ℝ :=
  if (k : ℝ) / 2 ≤ Real.log ((n.val : ℝ) + 1)
  then coefficient q a k n.val else 0

private theorem cutoff_pos (k : ℕ) : 0 < cutoff k := by
  unfold cutoff
  exact Nat.succ_pos _

private theorem coefficient_nonneg (q : ℕ) [NeZero q] (a : ZMod q) (k n : ℕ) :
    0 ≤ coefficient q a k n := by
  unfold coefficient
  exact mul_nonneg (div_nonneg (abs_nonneg _) (by positivity))
    (pow_nonneg (Real.log_nonneg (by simp)) _)

private theorem low (q : ℕ) [NeZero q] (a : ZMod q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |GRH.centeredMoebiusBilinear q a n| / ((n : ℝ) + 1) ≤ K := by
  obtain ⟨r, _, hr⟩ := GRH.centered_bilinear_log_moments_have_cubic_factorial_growth
  obtain ⟨K, hK, h⟩ := hr q
  refine ⟨K, hK, ?_⟩
  intro n
  have bdd := GRH.all_logarithmic_orders_for_centered_bilinear_and_rational_sums.2.2 q a (0 : ℕ)
  have h₀ : coefficient q a 0 n ≤ moment q a 0 := le_ciSup bdd n
  have hK₀ : moment q a 0 ≤ K := by
    simpa using ((h a).1 0).2
  simpa only [coefficient, pow_zero, mul_one] using h₀.trans hK₀

private theorem selected_nonneg (q : ℕ) [NeZero q] (a : ZMod q) (k : ℕ) :
    0 ≤ ⨆ n : Fin (cutoff k), aboveFloor q a k n := by
  let zero : Fin (cutoff k) := ⟨0, cutoff_pos k⟩
  have hn : 0 ≤ aboveFloor q a k zero := by
    unfold aboveFloor
    split_ifs <;> first | exact coefficient_nonneg q a k _ | exact le_rfl
  have hb : BddAbove (Set.range (aboveFloor q a k)) := (Set.finite_range _).bddAbove
  exact hn.trans (le_ciSup hb zero)

private theorem compare_cutoffs (q : ℕ) [NeZero q] (a : ZMod q) (k : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hr : ∀ n : ℕ, |GRH.centeredMoebiusBilinear q a n| / ((n : ℝ) + 1) ≤ K) :
    (⨆ n : Fin (cutoff k), coefficient q a k n.val) ≤
      (⨆ n : Fin (cutoff k), aboveFloor q a k n) + K * ((k : ℝ) / 2) ^ k := by
  haveI : Nonempty (Fin (cutoff k)) := ⟨⟨0, cutoff_pos k⟩⟩
  apply ciSup_le
  intro n
  by_cases hfloor : (k : ℝ) / 2 ≤ Real.log ((n.val : ℝ) + 1)
  · have hs := le_ciSup (Set.finite_range (aboveFloor q a k)).bddAbove n
    rw [aboveFloor, if_pos hfloor] at hs
    exact hs.trans (le_add_of_nonneg_right (by positivity))
  · have hl : 0 ≤ Real.log ((n.val : ℝ) + 1) := Real.log_nonneg (by simp)
    have hpow := pow_le_pow_left₀ hl (lt_of_not_ge hfloor).le k
    unfold coefficient
    exact (mul_le_mul (hr n.val) hpow (pow_nonneg hl _) hK).trans
      (le_add_of_nonneg_left (selected_nonneg q a k))

private theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h := Real.exp_one_lt_three
  nlinarith only [sq, h, sq_nonneg (Real.exp (1 / 2 : ℝ) - 2), Real.exp_pos (1 / 2 : ℝ)]

private theorem small_tail {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) (ht2 : t < 1 / 2)
    (j : ℕ) : K * (((j ^ 2 : ℕ) : ℝ) / 2) ^ (j ^ 2) * t ^ (j ^ 2) /
      ((j ^ 2).factorial : ℝ) ≤ K * (2 * t) ^ j := by
  let k := j ^ 2
  have ht0 : 0 ≤ 2 * t := by positivity
  have ht1 : 2 * t ≤ 1 := by linarith
  have hpow : (2 * t) ^ k ≤ (2 * t) ^ j :=
    pow_le_pow_of_le_one ht0 ht1 (by dsimp [k]; simpa only [pow_two] using Nat.le_mul_self j)
  have hfac := Real.pow_div_factorial_le_exp ((k : ℝ) / 2) (by positivity) k
  have hExp : Real.exp ((k : ℝ) / 2) ≤ (2 : ℝ) ^ k := by
    calc
      _ = Real.exp (1 / 2 : ℝ) ^ k := by rw [← Real.exp_nat_mul] <;> congr 1 <;> ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two k
  change K * ((k : ℝ) / 2) ^ k * t ^ k / (k.factorial : ℝ) ≤ _
  calc
    _ = K * (((k : ℝ) / 2) ^ k / (k.factorial : ℝ)) * t ^ k := by ring
    _ ≤ K * (2 : ℝ) ^ k * t ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfac.trans hExp) hK)
        (pow_nonneg ht.le _)
    _ = K * (2 * t) ^ k := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hK

theorem solution :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ t : ℝ, 0 < t → t < 1 / 2 →
      Summable (fun j : ℕ =>
        (⨆ n : Fin (⌊Real.exp ((((j ^ 2 : ℕ) : ℝ) + 1) ^ 3)⌋₊ + 1),
          coefficient q a (j ^ 2) n.val) * t ^ (j ^ 2) / ((j ^ 2).factorial : ℝ)) := by
  intro q _ a ha t ht ht2
  obtain ⟨K, hK, hlow⟩ := low q a
  have hselected : Summable (fun j : ℕ =>
      (⨆ n : Fin (cutoff (j ^ 2)), aboveFloor q a (j ^ 2) n) * t ^ (j ^ 2) /
        ((j ^ 2).factorial : ℝ)) :=
    GRH.finite_cutoff_square_moebius_moment_series_above_logarithmic_floor q a ha t ht ht2
  have hsmall : Summable (fun j : ℕ => K * (2 * t) ^ j) :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ 2*t) (by linarith : 2*t < 1)).mul_left K
  apply Summable.of_nonneg_of_le _ _ (hselected.add hsmall)
  · intro j
    haveI : Nonempty (Fin (cutoff (j ^ 2))) := ⟨⟨0, cutoff_pos _⟩⟩
    have h : 0 ≤ (⨆ n : Fin (cutoff (j ^ 2)), coefficient q a (j ^ 2) n.val) := by
      let n : Fin (cutoff (j ^ 2)) := ⟨0, cutoff_pos _⟩
      let f := fun m : Fin (cutoff (j ^ 2)) => coefficient q a (j ^ 2) m.val
      have hb : BddAbove (Set.range f) := (Set.finite_range _).bddAbove
      exact (coefficient_nonneg q a (j ^ 2) n.val).trans (le_ciSup hb n)
    exact div_nonneg (mul_nonneg h (pow_nonneg ht.le _)) (Nat.cast_nonneg _)
  · intro j
    let k := j ^ 2
    let big := ⨆ n : Fin (cutoff k), aboveFloor q a k n
    change (⨆ n : Fin (cutoff k), coefficient q a k n.val) * t ^ k / (k.factorial : ℝ) ≤
      big * t ^ k / (k.factorial : ℝ) + K * (2 * t) ^ j
    calc
      _ ≤ (big + K * ((k : ℝ) / 2) ^ k) * t ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (compare_cutoffs q a k hK hlow) (pow_nonneg ht.le _))
          (Nat.cast_nonneg _)
      _ = big * t ^ k / (k.factorial : ℝ) +
          K * ((k : ℝ) / 2) ^ k * t ^ k / (k.factorial : ℝ) := by ring
      _ ≤ _ := by simpa only [add_comm] using
        (add_le_add_left (small_tail hK ht ht2 j) (big * t ^ k / (k.factorial : ℝ)))
