-- Prove2me | Theorems.hex_00.hex_61.Thm_P2M_GlobalTheory_LB_eval_Hom_surjective_of_isPushout_66f0006efd65
-- name    : P2M_GlobalTheory_LB_eval_Hom_surjective_of_isPushout_66f0006efd65
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:13:25.39171+00:00
-- url     : https://prove2.me/theorems/0061292b-5814-58a7-8856-cce2272780fd
-- title:
--   P2 M Global Theory LB eval Hom surjective of is Pushout 66f0006efd65: P2 M Global Theory LB eval Hom surjective of is Pushout 66f0006efd65
-- statement:
--   The P2 M Global Theory LB eval Hom surjective of is Pushout 66f0006efd65 construction uses the P2 M Global Theory LB eval Hom surjective of is Pushout 66f0006efd65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsUniqueEqConstMulOriginSec.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsUniqueEqConstMulOriginSec.lean#L122-L134

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus RelAmple powOver)
open GlobalTheory.TangentOrigin GlobalTheory.LBGerm
open GlobalTheory
open GlobalTheory.LB
variable {X Y : Scheme.{0}} {U₀ U₁ : X.Opens} (u : Γ(X, U₀ ⊓ U₁)ˣ)

theorem P2M_GlobalTheory_LB_eval_Hom_surjective_of_isPushout_66f0006efd65 {A B C D : CommRingCat.{0}} {a : A ⟶ B} {b : A ⟶ C}
    {inl : B ⟶ D} {inr : C ⟶ D} (po : IsPushout a b inl inr) {R σ : Type} [CommRing R]
    (c : R →+* A) (r : σ → B) (h : Function.Surjective (MvPolynomial.eval₂Hom (a.hom.comp c) r)) :
    Function.Surjective (MvPolynomial.eval₂Hom inr.hom fun j => inl.hom (r j)) := by sorry

alias «GlobalTheory».«LB».«eval₂Hom_surjective_of_isPushout» := P2M_GlobalTheory_LB_eval_Hom_surjective_of_isPushout_66f0006efd65
