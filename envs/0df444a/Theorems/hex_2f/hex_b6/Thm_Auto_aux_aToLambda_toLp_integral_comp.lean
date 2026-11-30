-- Prove2me | Theorems.hex_2f.hex_b6.Thm_Auto_aux_aToLambda_toLp_integral_comp
-- name    : Auto.aux_aToLambda.toLp_integral_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:16:18.107252+00:00
-- url     : https://prove2.me/theorems/2fb6ff2d-1651-509b-b1fc-d4e989bc732b
-- title:
--   aux a To Lambda: to Lp integral comp
-- statement:
--   The aux a To Lambda construction uses the to Lp integral comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L648-L660
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L648-L660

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

theorem Auto.aux_aToLambda.toLp_integral_comp {d : ℕ}
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : Integrable g) :
    (∫ x : RealVector (d + 1), g (WithLp.toLp 2 x)) = ∫ z, g z := by sorry
