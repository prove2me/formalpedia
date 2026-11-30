-- Prove2me | Theorems.hex_0f.hex_b8.Thm_Auto_aux_aToLambda_mToK_oneTensorSquare_eq
-- name    : Auto.aux_aToLambda.mToK_oneTensorSquare_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:03:47.498728+00:00
-- url     : https://prove2.me/theorems/0fb872dd-2cbd-58a4-b9a3-a11c522e4cda
-- title:
--   aux a To Lambda: m To K one Tensor Square eq
-- statement:
--   The aux a To Lambda construction uses the m To K one Tensor Square eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L342-L349
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L342-L349

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}

theorem Auto.aux_aToLambda.mToK_oneTensorSquare_eq (phi : SchwartzMap ℝ ℝ)
    (u : RealVector 1 × ℝ) :
    mToK 1 (by omega) (fun y : RealVector 1 × RealVector 1 =>
      phi (y.1 0) * phi (y.2 0)) u =
      phi (u.1 0 + u.2) * phi u.2 := by sorry
