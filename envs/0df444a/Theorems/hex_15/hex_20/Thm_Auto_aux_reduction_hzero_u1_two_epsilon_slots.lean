-- Prove2me | Theorems.hex_15.hex_20.Thm_Auto_aux_reduction_hzero_u1_two_epsilon_slots
-- name    : Auto.aux_reduction_hzero_u1_two_epsilon_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:19.648134+00:00
-- url     : https://prove2.me/theorems/1520fd72-b242-40fc-b3c7-817368bcac14
-- title:
--   Auto: aux reduction hzero u1 two epsilon slots
-- statement:
--   The two rho scales in orientation one are controlled by the padded slots.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4221-L4292
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4221-L4292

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

theorem Auto.aux_reduction_hzero_u1_two_epsilon_slots (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 : ℝ)
    (hqu : q.orientation = 1) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1)) +
      (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1)) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        ∑ slot : Fin 8,
          aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by sorry
