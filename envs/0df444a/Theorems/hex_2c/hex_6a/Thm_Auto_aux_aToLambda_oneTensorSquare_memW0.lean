-- Prove2me | Theorems.hex_2c.hex_6a.Thm_Auto_aux_aToLambda_oneTensorSquare_memW0
-- name    : Auto.aux_aToLambda.oneTensorSquare_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:02:13.572779+00:00
-- url     : https://prove2.me/theorems/2c6ad03c-77fe-5d82-9a9f-b3f645eb9dfb
-- title:
--   aux a To Lambda: one Tensor Square mem W0
-- statement:
--   The aux a To Lambda construction uses the one Tensor Square mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L321-L340
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L321-L340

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

theorem Auto.aux_aToLambda.oneTensorSquare_memW0 (phi : SchwartzMap ℝ ℝ) :
    Auto.MemW0 (fun y : RealVector 1 × RealVector 1 =>
      phi (y.1 0) * phi (y.2 0)) := by sorry
