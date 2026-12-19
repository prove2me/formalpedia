-- Prove2me | solution 1 for PrimeGap186.kloosterman2_energy_and_small_primes
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:07:24.229489+00:00
-- url     : https://prove2.me/submissions/2d61bd16-f326-48b2-a0b3-a6cf3f7d60c6

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_ea.hex_ad.Thm_PrimeGap186_kloosterman2_second_moment
namespace PrimeGap186
variable (p : ℕ) [Fact p.Prime]
theorem kloosterman2_shifted_energy (A b : ZMod p) (hA : A ≠ 0) :
    ∑ t : ZMod p, ‖unnormalizedKloosterman2 p (A / (t+b))‖ ^ 2 =
      (p : ℝ) * (p - 1 : ℝ) := by
  rw [← kloosterman2_second_moment]
  let e := ((Equiv.addRight b).trans (Equiv.inv (ZMod p))).trans (Equiv.mulLeft₀ A hA)
  simp only [div_eq_mul_inv]
  exact e.sum_comp (fun c => ‖unnormalizedKloosterman2 p c‖ ^ 2)
end PrimeGap186
namespace PrimeGap186
variable (p : ℕ) [Fact p.Prime]

theorem kloosterman2_correlation_energy (A B : ZMod p) (hA : A ≠ 0) (hB : B ≠ 0) :
    ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
      (p : ℝ) * (p - 1 : ℝ) := by
  let f (t : ZMod p) := ‖unnormalizedKloosterman2 p (A / t)‖
  let g (t : ZMod p) := ‖unnormalizedKloosterman2 p (B / (t + 1))‖
  have hf : ∑ t, f t ^ 2 = (p : ℝ) * (p - 1 : ℝ) := by
    simpa [f] using kloosterman2_shifted_energy p A 0 hA
  have hg : ∑ t, g t ^ 2 = (p : ℝ) * (p - 1 : ℝ) :=
    kloosterman2_shifted_energy p B 1 hB
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t : ZMod p, (f t ^ 2 + g t ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro t _
      split
      · rw [norm_mul]
        change f t * g t ≤ _
        nlinarith [sq_nonneg (f t - g t)]
      · rw [norm_zero]
        positivity
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hf, hg]; ring

theorem kloosterman2_correlation_small (A B : ZMod p) (hA : A ≠ 0) (hB : B ≠ 0)
    (hp : p ≤ 66) :
    ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
        8 * (p : ℝ) * Real.sqrt (p : ℝ) := by
  have h : p ≤ 65 := by
    by_contra! hc
    have e : p = 66 := by omega
    exact (by decide : ¬ Nat.Prime 66) (e ▸ (Fact.out : Nat.Prime p))
  have hl : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have hu : (p : ℝ) ≤ 65 := by exact_mod_cast h
  have he : (p : ℝ) - 1 ≤ 8 * Real.sqrt p := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity), Real.sqrt_nonneg (p : ℝ),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  exact (kloosterman2_correlation_energy p A B hA hB).trans
    (by nlinarith [mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ p by positivity)])
end PrimeGap186
open PrimeGap186
theorem solution (p : ℕ) [Fact p.Prime] (A B : ZMod p) (hA : A ≠ 0) (hB : B ≠ 0) :
    ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
      (p : ℝ) * (p - 1 : ℝ) ∧
    (p ≤ 66 → ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
        8 * (p : ℝ) * Real.sqrt (p : ℝ)) := by
  exact ⟨kloosterman2_correlation_energy p A B hA hB, kloosterman2_correlation_small p A B hA hB⟩
