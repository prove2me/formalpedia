-- Prove2me | Theorems.hex_2d.hex_3d.Thm_GlobalTheory_FlagCmp_mix_chg_diagonal
-- name    : GlobalTheory.FlagCmp.mix_chg_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:41.593657+00:00
-- url     : https://prove2.me/theorems/2d3dc9ed-2415-5767-8775-e193c2d17b6d
-- title:
--   Flag Cmp: mix chg diagonal
-- statement:
--   The Flag Cmp construction uses the mix chg diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleSectionLiftsMetric.lean#L151-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleSectionLiftsMetric.lean#L151-L158

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_4e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArFunRestrictInl
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralLeadingMinorFlagDensityPosDef
import Definitions.hex_0a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimensionStatement
import Definitions.hex_ef.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotalStatement
import Definitions.hex_f2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectionSurjectiveStatement
import Definitions.hex_05.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsFormStatement
import Definitions.hex_87.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernMatrixIsFormStatement
import Definitions.hex_8a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatLinearCombinationStatement
import Definitions.hex_42.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyPartitionDensityStatement
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalisationGenericSmoothCoverStatement
import Definitions.hex_4a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChartLiftStatement
import Definitions.hex_a3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChartMetricCompatStatement
import Definitions.hex_c4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixPullbackChartStatement
import Definitions.hex_63.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetricsStatement
import Definitions.hex_01.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSumStatement
import Definitions.hex_7f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeBoundaryTermSumIdentityStatement
import Definitions.hex_fa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZeroStatement
import Definitions.hex_8b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagHeightPairingPullbackDegreeStatement
import Definitions.hex_2c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegralStatement
import Definitions.hex_a6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentFlagsHeightComparisonStatement
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSectionLiftsMetric
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.FlagCmp

theorem GlobalTheory.FlagCmp.mix_chg_diagonal {d : ℕ} {α : Type} [Fintype α] [DecidableEq α] (e : Fin (d + 1) ≃ α) (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (a m : α → ℝ) : mix d (chg J (diagonal fun j => (a (e j) : ℂ))) (chg J (diagonal fun j => (m (e j) : ℂ))) =
      ‖J.det‖ ^ 2 / Real.pi ^ (d + 1) * (d.factorial * ∑ s, m s * ∏ s' ∈ Finset.univ.erase s, a s') := by sorry
