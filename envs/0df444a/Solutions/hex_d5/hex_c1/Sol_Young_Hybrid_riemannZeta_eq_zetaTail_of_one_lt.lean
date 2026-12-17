-- Prove2me | solution 1 for Young.Hybrid.riemannZeta_eq_zetaTail_of_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:58:46.675392+00:00
-- url     : https://prove2.me/submissions/75fe200c-f61e-4c41-b007-f94eb67f490c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The Dirichlet series of Lemma 5.1 (blueprint, stage 4)

For `c, d ≥ 1` the blueprint's series is
`Z_{c,d}(s) = ∑_{m ∣ c^∞} ∑_{(n, cd) = 1} (n/φ(n)) (mn)^{-s}`.
Its coefficient at `n` depends only on the primes of `n`: a prime `p ∣ c` contributes `1`, a prime
`p ∣ d` with `p ∤ c` kills the term, and any other prime contributes `p/(p-1)`. So the coefficient
is `zCoef c d = ∏_{p ∣ n} g(p)`, a multiplicative function.

With `e_p(s) = 1 + p^{-s}/(p-1)` (this is the blueprint's `1 + p^{-1-s}/(1-p^{-1})`):

* `zSeries_hasSum`: for `Re s > 1`, `∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`, where
  `P(s) = ∏_p e_p(s)`, `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹` and
  `δ_d(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`.
* `differentiableOn_eProd`: `P` is holomorphic on `Re s > 0`, so `zCont c d = ζ P ν_c δ_d` is
  holomorphic on `Re s > 0` except at `s = 1` (`differentiableAt_zCont`).
* `tendsto_zCont_residue`: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)` as `s → 1`.
* `eProd_one`: `P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.
* Bounds on `Re s ≥ ε`: `norm_eProd_le` (`|P(s)| ≤ C_ε`), `norm_nuFac_le` (`|ν_c(s)| ≤ C_ε c^ε`)
  and `norm_deltaFac_le` (`|δ_d(s)| ≤ C_ε d^ε`).
-/

open Finset Complex Filter Topology

namespace Young.Hybrid

/-! ### `B^{ω(n)} ≪_ε n^ε` -/



/-! ### The local factor `e_p(s)` -/





















/-! ### The Euler product `P(s) = ∏_p e_p(s)` -/



















/-! ### The coefficients and the finite correction factors -/









































/-! ### Holomorphy and the residue at `s = 1` -/











/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set









theorem zetaTail_eq (s : ℂ) :
    zetaTail s = ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [zetaTail, mellin]
  have : (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • fractTail t) =
      (Ioi (1 : ℝ)).indicator (fun t ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    ext t
    unfold fractTail
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, mul_comm, neg_add']
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  rw [this, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem integrableOn_fract_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hI : IntegrableOn (fun t : ℝ ↦ t ^ (-s.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine hI.mono' ?_ ?_
  · refine (Measurable.mul (Complex.measurable_ofReal.comp measurable_fract) ?_).aestronglyMeasurable
    exact (Complex.measurable_ofReal.pow_const _)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t),
      norm_cpow_eq_rpow_re_of_pos ht0]
    have : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [this]
    calc Int.fract t * t ^ (-s.re - 1) ≤ 1 * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (Int.fract_lt_one t).le (by positivity)
      _ = t ^ (-s.re - 1) := one_mul _













end Young.Hybrid



open Finset Complex Filter Topology
open Young
open Young.Hybrid
open MeasureTheory Set

/-- For `Re s > 1`: `ζ(s) = s/(s-1) - s G(s)`. -/
theorem solution {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * zetaTail s := by
  have hs0 : 0 < s.re := by linarith
  have hO : (fun n ↦ ∑ k ∈ Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    simp
  rw [← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_one_iff.2 hs) hO]
  have hfl : ∀ t ∈ Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    simp only [Pi.one_apply, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    have hfloor : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      rw [Int.fract, ← Int.natCast_floor_eq_floor ht0.le]
      push_cast
      ring
    rw [hfloor, sub_mul]
    congr 1
    rw [show -s = 1 + (-(s + 1)) by ring, cpow_add _ _ htc, cpow_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hfl, integral_sub, integral_Ioi_cpow_of_lt
    (by simp; linarith) one_pos, ← zetaTail_eq]
  · have hs1 : s - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hs; simp at hs
    have hs1' : 1 - s ≠ 0 := fun h ↦ hs1 (by linear_combination -h)
    rw [Complex.ofReal_one, one_cpow]
    rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg, mul_sub, mul_one_div]
  · exact integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  · exact integrableOn_fract_cpow hs0
