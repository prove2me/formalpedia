-- Prove2me | Theorems.hex_14.hex_88.Thm_Auto_aux_aToLambda_rawTwistedSquareIntegrand_integrable
-- name    : Auto.aux_aToLambda.rawTwistedSquareIntegrand_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:41:58.724768+00:00
-- url     : https://prove2.me/theorems/1488da0b-dc4b-5f27-8a68-ef16c481352b
-- title:
--   aux a To Lambda: raw Twisted Square Integrand integrable
-- statement:
--   The aux a To Lambda construction uses the raw Twisted Square Integrand integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L477-L530
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L477-L530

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

theorem Auto.aux_aToLambda.rawTwistedSquareIntegrand_integrable {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    Integrable (rawTwistedSquareIntegrand phi f) := by sorry
