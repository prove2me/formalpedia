-- Prove2me | Theorems.hex_36.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_continuous_gradMat_1619cd307873
-- name    : P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_continuous_gradMat_1619cd307873
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T00:28:22.097007+00:00
-- url     : https://prove2.me/theorems/36ba612a-d416-4b13-97b6-66544d4e201d
-- title:
--   P2 M Ground Theory Heights  Heights Chart Integration By Parts Symmetry continuous grad Mat 1619cd307873: P2 M Ground Theory Heights  Heights Chart Integration By Parts Symmetry continuous grad Mat 16
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Integration By Parts Symmetry continuous grad Mat 1619cd307873 construction uses the P2 M Ground Theory Heights  Heights Chart Integration By Parts Symmetry continuous grad Mat 1619cd307873 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/ChartCutoffParts.lean#L166-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/ChartCutoffParts.lean#L166-L177

import Mathlib
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_c7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartCutoffEnergy
import Definitions.hex_de.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyCocycle
import Definitions.hex_fc.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergySwap
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartCutoffParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A Matrix MeasureTheory Filter Topology
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_continuous_gradMat_1619cd307873 {v w : (Fin D → ℂ) → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    Continuous (gradMat v w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartIntegrationByPartsSymmetry».«continuous_gradMat» := P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_continuous_gradMat_1619cd307873
