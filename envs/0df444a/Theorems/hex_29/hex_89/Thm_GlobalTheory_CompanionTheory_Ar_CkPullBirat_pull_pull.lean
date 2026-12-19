-- Prove2me | Theorems.hex_29.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_CkPullBirat_pull_pull
-- name    : GlobalTheory.CompanionTheory.Ar.CkPullBirat.pull_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T04:09:15.19699+00:00
-- url     : https://prove2.me/theorems/29896a75-b785-5e0c-b375-320231d8d951
-- title:
--   Ck Pull Birat: pull pull
-- statement:
--   The Ck Pull Birat construction uses the pull pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SameGenericBaseExtension.lean#L151-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SameGenericBaseExtension.lean#L151-L171

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Definitions.hex_3f.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPull
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_09.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChain
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagDifferenceStatement
import Definitions.hex_8b.hex_f2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullPreserve
import Definitions.hex_f8.hex_5c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XRelabelBundle
import Definitions.hex_00.hex_15.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CkPullBirat
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)

theorem GlobalTheory.CompanionTheory.Ar.CkPullBirat.pull_pull {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type}
    [Field Ω] [Algebra O Ω] {K K' K₁ : Type} [Fintype K] [Fintype K'] [Fintype K₁]
    {ι : K → Type} {ι' : K' → Type} {ι₁ : K₁ → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
    [∀ k, Fintype (ι₁ k)] (x : (Σ k, ι k) → Ω) (z : (Σ k, ι' k) → Ω) (z₁ : (Σ k, ι₁ k) → Ω)
    {N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] (E : ChartBundle O (mseg x) N V)
    (EB : ChartBundle O (mseg (joinCoord x z)) N V)
    (E₁ : ChartBundle O (mseg (joinCoord (joinCoord x z) z₁)) N V)
    (E₂ : ChartBundle O (mseg (joinCoord x (joinCoord z z₁))) N V)
    (hp : IsPull O x z E EB) (hp₁ : IsPull O (joinCoord x z) z₁ EB E₁)
    (hc : ∀ s, mseg (joinCoord x (joinCoord z z₁)) s =
        mseg (joinCoord (joinCoord x z) z₁) (assocChart s) ∧
      chartRing O (mseg (joinCoord x (joinCoord z z₁))) s =
        chartRing O (mseg (joinCoord (joinCoord x z) z₁)) (assocChart s))
    (hl : ∀ s, E₂.lat s = E₁.lat (assocChart s)) :
    IsPull O x (joinCoord z z₁) E E₂ := by sorry
