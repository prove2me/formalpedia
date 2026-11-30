-- Prove2me | Theorems.hex_34.hex_80.Thm_Auto_aux_reduction_hzero_u0_two_epsilon_slots
-- name    : Auto.aux_reduction_hzero_u0_two_epsilon_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:42.935854+00:00
-- url     : https://prove2.me/theorems/34805b83-29d7-5fec-a976-eba5cf354bf2
-- title:
--   Auto: aux reduction hzero u0 two epsilon slots
-- statement:
--   The two rho scales in orientation zero are controlled by the eight tagged slots.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4164-L4218
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4164-L4218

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

theorem Auto.aux_reduction_hzero_u0_two_epsilon_slots (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ)
    (hqu : q.orientation = 0) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)) +
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        ∑ slot : Fin 8,
          aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by sorry
