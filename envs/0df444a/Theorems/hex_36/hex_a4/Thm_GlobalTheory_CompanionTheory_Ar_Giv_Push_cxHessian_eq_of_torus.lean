-- Prove2me | Theorems.hex_36.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_cxHessian_eq_of_torus
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Push.cxHessian_eq_of_torus
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:56.165279+00:00
-- url     : https://prove2.me/theorems/36a4a424-be66-5281-8d08-f65acb12fa55
-- title:
--   Push: cx Hessian eq of torus
-- statement:
--   The Push construction uses the cx Hessian eq of torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartIntegralPotentialLocallyFinite.lean#L85-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartIntegralPotentialLocallyFinite.lean#L85-L136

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.Push.cxHessian_eq_of_torus (L : HermLine ι) (r : ℝ) {γ γ' : (Fin e → ℂ) → (Σ k, ι k) → ℂ}
    {y : Fin e → ℂ} (hγ : AnalyticAt ℂ γ y) (hγ' : AnalyticAt ℂ γ' y)
    (hy : ∀ k, ∃ i, γ y ⟨k, i⟩ ≠ 0)
    (hrel : ∀ᶠ y' in 𝓝 y, ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ γ' y' = bsmul c (γ y'))
    {ψ : (Fin e → ℂ) → ℝ} (hψ : ContDiffAt ℝ 2 ψ y) {G₁ : (Fin e → ℂ) → ℂ}
    (hG₁ : AnalyticAt ℂ G₁ y)
    (hpot : ∀ᶠ y' in 𝓝 y, ψ y' - r * Real.log (L.h (γ y')) = (G₁ y').re) :
    cxHessian (fun y' => r * Real.log (L.h (γ' y'))) y = cxHessian ψ y := by sorry
