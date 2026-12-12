-- Prove2me | Theorems.hex_22.hex_f1.Thm_GlobalTheory_CompanionTheory_Conc_half_of_cover
-- name    : GlobalTheory.CompanionTheory.Conc.half_of_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:32:00.634095+00:00
-- url     : https://prove2.me/theorems/22f17389-41ac-58f1-a7a0-ddb6ffa962c7
-- title:
--   Conc: half of cover
-- statement:
--   The Conc construction uses the half of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TypedSpaceApproximation.lean#L355-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TypedSpaceApproximation.lean#L355-L464

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
import Definitions.hex_46.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_AutomorphicLipschitz_NiceAut
import Definitions.hex_d2.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UpdateLeUpdate
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_27.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundConstantTermStatement
import Definitions.hex_ab.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundOfArchimedeanLipschitzStatement
import Definitions.hex_d1.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousArchimedeanSmoothingStatement
import Definitions.hex_a0.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingLipschitzBoundStatement
import Definitions.hex_98.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformFamilySmoothingStatement
import Definitions.hex_b9.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundSmoothingStatement
import Definitions.hex_39.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KilledByPolynomialSmoothingStatement
import Definitions.hex_af.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundSiegelSetStatement
import Definitions.hex_1a.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelEigenfunctionBoundStatement
import Definitions.hex_ea.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLatticePointsSiegelStatement
import Definitions.hex_54.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsExponentPolynomialDiscreteStatement
import Definitions.hex_f7.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingFundamentalDomainIntegralStatement
import Definitions.hex_b3.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingFundamentalDomainBoundStatement
import Definitions.hex_b9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelEigenfunctionEquicontinuousStatement
import Definitions.hex_8b.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenIntegralSubgroupStatement
import Definitions.hex_56.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSpaceApproximation
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]

theorem GlobalTheory.CompanionTheory.Conc.half_of_cover {F Ω Sl : Set (G)} (hF : IsFundamentalDomain (Γ) F μ) (hΩ : IsCompact Ω)
    (hS : ∀ x, ∃ γ ∈ Γ, γ * x ∈ Sl) {ψ f : G → ℂ} (hψ : Continuous ψ) (hf : Continuous f)
    (lψ : ∀ γ ∈ Γ, ∀ g, ψ (γ * g) = ψ g) (lf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g)
    (h1 : (∫⁻ x in F, ‖ψ x‖ₑ ^ 2 ∂μ) = 1) (h2 : ∫⁻ x in F, ‖ψ x - f x‖ₑ ^ 2 ∂μ ≤ 1 / 8)
    (h3 : ∫⁻ x in Sl \ Ω, ‖f x‖ₑ ^ 2 ∂μ ≤ 1 / 8) : 1 ≤ 2 * ∫⁻ x in Ω, ‖ψ x‖ₑ ^ 2 ∂μ := by sorry
