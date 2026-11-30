-- Prove2me | Theorems.hex_28.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Nform_im_period_point
-- name    : GlobalTheory.CompanionTheory.Ar.Nform.im_period_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:57:27.516264+00:00
-- url     : https://prove2.me/theorems/280f0e80-1c1a-55a7-ae82-d4b4ef2721e5
-- title:
--   Nform: im period point
-- statement:
--   The Nform construction uses the im period point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaNormInPeriodCoordinates.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaNormInPeriodCoordinates.lean#L37-L41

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
import Definitions.hex_b7.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaNormInPeriodCoordinates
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Nform

theorem GlobalTheory.CompanionTheory.Ar.Nform.im_period_point {g : ℕ} (X Y : Matrix (Fin g) (Fin g) ℝ) (u₁ u₂ : Fin g → ℝ) :
    (fun i => (((GroundTheory.Heights₂.Heights.periodMatrix X Y).mulVec (fun i => (u₁ i : ℂ)) +
      (fun i => (u₂ i : ℂ))) i).im) = Y.mulVec u₁ := by sorry
