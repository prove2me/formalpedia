-- Prove2me | Theorems.hex_19.hex_81.Thm_Auto_aux_reductionSigmaScalePair_sqrt
-- name    : Auto.aux_reductionSigmaScalePair_sqrt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:05.984412+00:00
-- url     : https://prove2.me/theorems/198119a6-2169-527d-990d-5d8a596d4d1d
-- title:
--   Auto: aux reduction Sigma Scale Pair sqrt
-- statement:
--   The Euclidean combination of the two auxiliary sigma scales recovers the
--   original dilated scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6256-L6280
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6256-L6280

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

theorem Auto.aux_reductionSigmaScalePair_sqrt (D : ReductionData) (h : ℕ) (r : ℤ) :
    Real.sqrt ((aux_reductionSigmaScalePair D h 0 r) ^ 2 +
      (aux_reductionSigmaScalePair D h 1 r) ^ 2) = (2 : ℝ) ^ h * D.a r := by sorry
