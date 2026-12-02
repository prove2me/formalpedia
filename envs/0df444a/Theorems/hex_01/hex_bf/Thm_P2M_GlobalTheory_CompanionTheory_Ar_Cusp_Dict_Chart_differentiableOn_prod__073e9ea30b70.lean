-- Prove2me | Theorems.hex_01.hex_bf.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Chart_differentiableOn_prod__073e9ea30b70
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Chart_differentiableOn_prod__073e9ea30b70
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T17:35:56.496777+00:00
-- url     : https://prove2.me/theorems/01bfa368-3c69-5a82-a7a9-9d1ed33fbad8
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Dict Chart differentiable On prod  073e9ea30b70: P2 M Global Theory Companion Theory Ar Cusp Dict Chart differentiable On prod  073e9ea30b70
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Dict Chart differentiable On prod  073e9ea30b70 construction uses the P2 M Global Theory Companion Theory Ar Cusp Dict Chart differentiable On prod  073e9ea30b70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicAdaptedFrameOnBall.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicAdaptedFrameOnBall.lean#L31-L33

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_e0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PPartRealSmul
import Definitions.hex_93.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAdaptedFrameBisStatement
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_07.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicEigenProjectionOnBallStatement
import Definitions.hex_8f.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodExtensionImaginaryFormStatement
import Definitions.hex_4f.hex_10.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenProjectionInEigenspaceStatement
import Definitions.hex_96.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameHermitianProductStatement
import Definitions.hex_ec.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SignatureUnitaryBlocksInvertibleStatement
import Definitions.hex_17.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameBallCoordinateStatement
import Definitions.hex_af.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentOfGramDetUnitStatement
import Definitions.hex_09.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicCoefficientsInFrameStatement
import Definitions.hex_2c.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallDomainOpenConvexZeroStatement
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallPotentialFormulaStatement
import Definitions.hex_18.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetChangeStatement
import Definitions.hex_0b.hex_80.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideAlt
import Definitions.hex_b6.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicAdaptedFrameOnBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Chart

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Chart_differentiableOn_prod__073e9ea30b70 {n : ℕ} {U : Set (Fin n → ℂ)} {ι : Type} (u : Finset ι) {f : ι → (Fin n → ℂ) → ℂ}
    (h : ∀ i ∈ u, DifferentiableOn ℂ (f i) U) : DifferentiableOn ℂ (fun t => ∏ i ∈ u, f i t) U := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«Dict».«Chart».«differentiableOn_prod'» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Chart_differentiableOn_prod__073e9ea30b70
