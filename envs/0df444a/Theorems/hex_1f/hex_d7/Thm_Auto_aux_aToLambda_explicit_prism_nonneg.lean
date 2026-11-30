-- Prove2me | Theorems.hex_1f.hex_d7.Thm_Auto_aux_aToLambda_explicit_prism_nonneg
-- name    : Auto.aux_aToLambda_explicit_prism_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:16:26.064928+00:00
-- url     : https://prove2.me/theorems/1fd70adb-38a3-56fd-8ee0-cfe494497f21
-- title:
--   Auto: aux a To Lambda explicit prism nonneg
-- statement:
--   The Auto construction uses the aux a To Lambda explicit prism nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L776-L783
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L776-L783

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
open aux_aToLambda

theorem Auto.aux_aToLambda_explicit_prism_nonneg {d : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    0 ≤ prismForm (d + 1) 1 (by omega) (by omega)
      (fun y ↦ phi (y.1 0) * phi (y.2 0))
      (fun i x ↦ transformedFunctions f i x) := by sorry
