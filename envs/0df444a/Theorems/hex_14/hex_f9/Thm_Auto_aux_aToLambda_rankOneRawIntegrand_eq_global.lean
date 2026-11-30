-- Prove2me | Theorems.hex_14.hex_f9.Thm_Auto_aux_aToLambda_rankOneRawIntegrand_eq_global
-- name    : Auto.aux_aToLambda.rankOneRawIntegrand_eq_global
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:41:40.056343+00:00
-- url     : https://prove2.me/theorems/14f94352-c3aa-5064-86ac-3c333871e726
-- title:
--   aux a To Lambda: rank One Raw Integrand eq global
-- statement:
--   The aux a To Lambda construction uses the rank One Raw Integrand eq global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L463-L475
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L463-L475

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

theorem Auto.aux_aToLambda.rankOneRawIntegrand_eq_global {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (p : (RealVector 1 × RealVector 1) × RealVector (d + 1)) :
    aux_rankOneRawIntegrand (d + 1) (by omega) 1 phi
      (transformedFunctions f) p =
      rawTwistedSquareIntegrand phi f
        (globalChange d (aux_baseReorderOne (d + 1) p)) := by sorry
