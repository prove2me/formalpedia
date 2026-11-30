-- Prove2me | Theorems.hex_0a.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_exists_localInverse
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Push.exists_localInverse
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:55.771108+00:00
-- url     : https://prove2.me/theorems/0acf405d-89e5-559f-86df-a0c51d53020a
-- title:
--   Push: exists local Inverse
-- statement:
--   The Push construction uses the exists local Inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartIntegralPotentialLocallyFinite.lean#L29-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartIntegralPotentialLocallyFinite.lean#L29-L83

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_eb.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeSheet
import Definitions.hex_c8.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreFinite
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
import Definitions.hex_be.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeI
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Definitions.hex_8e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensDivJacN
import Definitions.hex_f8.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartIntegralPotentialLocallyFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Push
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Giv.Push.exists_localInverse (M : CxModel P e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (E : Set M.Xc) (x : M.Xc) (hx : x ∉ modelBad M Ψ E) (j : Fin M.atlas.n)
    (hj : x ∈ (M.atlas.chart j).source) :
    ∃ σ : (Fin e → ℂ) → (Fin e → ℂ), AnalyticAt ℂ σ (modelQ M Ψ x) ∧
      σ (modelQ M Ψ x) = M.atlas.chart j x ∧
      Complex.normSq (ReciprocityTheory.AnForm.A.jacC σ (modelQ M Ψ x)).det =
        (‖LinearMap.det (fderiv ℂ (modelQ M Ψ ∘ (M.atlas.chart j).symm) (M.atlas.chart j x) :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))‖ ^ 2)⁻¹ ∧
      ∀ᶠ x' in 𝓝 x, σ (modelQ M Ψ x') = M.atlas.chart j x' ∧ x' ∈ (M.atlas.chart j).source := by sorry
