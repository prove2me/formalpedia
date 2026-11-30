-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsCutoff_sqrt_mul_sqrt_le_190b910ca07d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:41:55.942058+00:00
-- url     : https://prove2.me/submissions/1df0fb95-db8b-49cf-ba34-ac8008ea5a79

import Mathlib
import Definitions.hex_2f.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartIbpSteps
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartCutoffParts
import Definitions.hex_ee.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyIntegrable
import Definitions.hex_0f.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PHermFormCompare
import Definitions.hex_5e.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartIbpCutoff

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A Matrix MeasureTheory Filter Topology
open ChartIntegrationByPartsSymmetry
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartIntegrationByPartsCutoff
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartIntegrationByPartsCutoff
theorem _root_.solution {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    Real.sqrt a * Real.sqrt b ≤ ε * a + b / (4 * ε) := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := sq_nonneg (2 * ε * Real.sqrt a - Real.sqrt b)
  have h4 : 0 < 4 * ε := by positivity
  have key : 4 * ε * (Real.sqrt a * Real.sqrt b) ≤ 4 * ε * (ε * a + b / (4 * ε)) := by
    rw [mul_add, mul_div_cancel₀ _ h4.ne']
    have e : (2 * ε * Real.sqrt a - Real.sqrt b) ^ 2 =
        4 * ε * (ε * a) + b - 4 * ε * (Real.sqrt a * Real.sqrt b) := by
      rw [sub_sq, mul_pow, mul_pow, h1, h2]
      ring
    linarith
  exact le_of_mul_le_mul_left key h4
end GroundTheory.Heights₂.Heights.ChartIntegrationByPartsCutoff
