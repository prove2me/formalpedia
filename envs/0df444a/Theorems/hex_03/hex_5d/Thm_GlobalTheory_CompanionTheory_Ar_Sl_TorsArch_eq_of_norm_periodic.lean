-- Prove2me | Theorems.hex_03.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_eq_of_norm_periodic
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.eq_of_norm_periodic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:09:19.843852+00:00
-- url     : https://prove2.me/theorems/035d2ece-59bf-58de-8b5d-992fbff97aa4
-- title:
--   Tors Arch: eq of norm periodic
-- statement:
--   The Tors Arch construction uses the eq of norm periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TorsionValueNormEqThetaNorm.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TorsionValueNormEqThetaNorm.lean#L16-L40

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch

theorem GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.eq_of_norm_periodic {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ))
    (hf : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) {W : (Fin g → ℂ) → ℂ} (hW : Differentiable ℂ W)
    (hp : ∀ l ∈ Λ, ∀ z, ‖W (z + l)‖ = ‖W z‖) (z w : Fin g → ℂ) : W z = W w := by sorry
