-- Prove2me | solution 1 for Real.lintegral_Icc_rpow_mul_sub_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:06.549396+00:00
-- url     : https://prove2.me/submissions/5349fd20-6194-48a2-8af2-0b0772843dea

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Theorems.hex_9a.hex_ff.Thm_Real_integrableOn_Icc_rpow_mul_sub_rpow
public import Theorems.hex_b2.hex_5e.Thm_Real_integral_Icc_rpow_mul_sub_rpow

set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Real
namespace Real
theorem _root_.solution {a c s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) :
    ∫⁻ x in Set.Icc 0 s, ENNReal.ofReal (x ^ (a - 1) * (s - x) ^ (c - 1)) =
      ENNReal.ofReal (s ^ (a + c - 1) * ProbabilityTheory.beta a c) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Icc_rpow_mul_sub_rpow ha hc hs.le)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.1 _)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))]
  rw [integral_Icc_rpow_mul_sub_rpow ha hc hs]
end Real
