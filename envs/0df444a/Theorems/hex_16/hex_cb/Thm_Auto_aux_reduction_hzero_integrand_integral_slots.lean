-- Prove2me | Theorems.hex_16.hex_cb.Thm_Auto_aux_reduction_hzero_integrand_integral_slots
-- name    : Auto.aux_reduction_hzero_integrand_integral_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:55.923456+00:00
-- url     : https://prove2.me/theorems/16cb0967-e7ac-5573-b1ee-db4a89416f31
-- title:
--   Auto: aux reduction hzero integrand integral slots
-- statement:
--   Integrate one height-zero integrand and charge it to its labeled slots.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4430-L4472
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4430-L4472

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_hzero_integrand_integral_slots (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ) :
    (∫ p : ℝ, aux_reduction_hzero_integrand D q j w0 w1 p) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        ∑ slot : Fin 8,
          aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by sorry
