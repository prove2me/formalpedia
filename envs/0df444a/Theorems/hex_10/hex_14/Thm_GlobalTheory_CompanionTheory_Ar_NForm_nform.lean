-- Prove2me | Theorems.hex_10.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_NForm_nform
-- name    : GlobalTheory.CompanionTheory.Ar.NForm.nform
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:16:25.221157+00:00
-- url     : https://prove2.me/theorems/1014d9ca-4242-5e48-aa11-99611dddab42
-- title:
--   NForm: nform
-- statement:
--   The NForm construction uses the nform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionEvenBound.lean#L174-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionEvenBound.lean#L174-L352

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5b.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KernelsMatrix
import Definitions.hex_8e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_AssemblyAnalytic
import Definitions.hex_84.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Assembly
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_1e.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordSiegel
import Definitions.hex_74.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSymplecticBasisPrincipalPolarizationStatement
import Definitions.hex_c9.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianFormPeriodMatrixNormalFormStatement
import Definitions.hex_c6.hex_94.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealPartGramInSymplecticGroupStatement
import Definitions.hex_49.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SemicharacterThetaCharacteristicStatement
import Definitions.hex_d1.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionCanonicalMultiplierStatement
import Definitions.hex_90.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionCanonicalFormStatement
import Definitions.hex_a8.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaNormInPeriodCoordinatesStatement
import Definitions.hex_93.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaZeroDivisorJetBoundStatement
import Definitions.hex_e3.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionEvenBound
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.NForm

theorem GlobalTheory.CompanionTheory.Ar.NForm.nform : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ} (a : ArchFrame P z g), 1 ≤ g → (∀ l l' : a.u.Λ, ∃ k : ℤ, (a.herm l l').im = k) → (∀ w : Fin g → ℂ, (∀ l : a.u.Λ, ∃ k : ℤ, (a.herm w l).im = k) → w ∈ a.u.Λ) → (∀ l l' : a.u.Λ, a.χ (l + l') = a.χ l * a.χ l' * Complex.exp (Real.pi * Complex.I * (a.herm l l').im)) → (∀ l : a.u.Λ, a.χ l ^ 2 = 1) → ∀ (θ : (Fin g → ℂ) → ℂ) (b : ℝ), a.IsTheta 1 θ → a.IsThetaMeanSquareNorm θ b → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ √(2 * g) ∧ (∀ w, a.nrm 1 θ w ≤ b * Real.exp (g * Real.log (1 + 1 / ρ) + C₀ * g * Real.log (2 * g))) ∧ ∀ᶠ m : ℕ in Filter.atTop, ∀ (Ix : Type) [Fintype Ix] (r : Ix → Fin g → ℂ), (∀ i, (m : ℂ) • r i ∈ a.u.Λ ∧ θ (r i) ≠ 0) → (∀ w : Fin g → ℂ, (m : ℂ) • w ∈ a.u.Λ → θ w ≠ 0 → ∃! i, w - r i ∈ a.u.Λ) → Nonempty Ix ∧ (Fintype.card Ix : ℝ) * (Real.pi / 96 * (ρ ^ 2)⁻¹ - (g * Real.log (1 + 1 / ρ) + C₀ * g * Real.log (2 * g))) ≤ ∑ i, -Real.log (a.nrm 1 θ (r i) / b) := by sorry
