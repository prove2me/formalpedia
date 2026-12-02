-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartIbpSymm_proof_91d0da0c07ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:26:14.999171+00:00
-- url     : https://prove2.me/submissions/9b515c12-e553-456c-b270-119075ec4157

import Mathlib
import Definitions.hex_9f.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartIbpSymm
import Definitions.hex_2f.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartIbpSteps
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartCutoffParts
import Definitions.hex_97.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartIbpSymm
import Theorems.hex_67.hex_98.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_chartCutoff_le_one_40af82f0b80c
import Theorems.hex_23.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_chartCutoff_nonneg_a1e019ababf0
import Theorems.hex_dc.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_contDiff_chartCutoff_0f9401d268fc
import Theorems.hex_96.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_integrable_pot_mul_maDensity_fa3584876d5e
import Theorems.hex_3e.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_tendsto_chartCutoff_a7c11729e7ae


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
open ReciprocityTheory.ChartRestriction.G.Geo Matrix MeasureTheory Filter Topology ChartIntegrationByPartsSymmetry
open scoped ComplexOrder
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace ChartIbpSymm
theorem _root_.solution (hCut : ChartIbpCutoff.Statement) : ChartIbpSymm.Statement := by
  intro n A B C D T hA hB hC hD hT
  have hF := integrable_pot_mul_maDensity hA hB hC hD hT
  have hG := integrable_pot_mul_maDensity hC hD hA hB hT
  have hFG := hF.sub hG
  have hlim : Tendsto (fun k : ℕ => ∫ y : Fin (n + 1) → ℂ, chartCutoff k y *
      ((hermChartPot A y - hermChartPot B y) *
          maDensity (Fin.cons (fun y' => hermChartPot C y' - hermChartPot D y')
            fun i => hermChartPot (T i)) y -
        (hermChartPot C y - hermChartPot D y) *
          maDensity (Fin.cons (fun y' => hermChartPot A y' - hermChartPot B y')
            fun i => hermChartPot (T i)) y))
      atTop (𝓝 (∫ y : Fin (n + 1) → ℂ,
        ((hermChartPot A y - hermChartPot B y) *
            maDensity (Fin.cons (fun y' => hermChartPot C y' - hermChartPot D y')
              fun i => hermChartPot (T i)) y -
          (hermChartPot C y - hermChartPot D y) *
            maDensity (Fin.cons (fun y' => hermChartPot A y' - hermChartPot B y')
              fun i => hermChartPot (T i)) y))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k => ?_) hFG.norm (fun k => ?_) ?_
    · exact (contDiff_chartCutoff k 0).continuous.aestronglyMeasurable.mul hFG.aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (chartCutoff_nonneg k y)]
      exact chartCutoff_le_one k y
    · refine Eventually.of_forall fun y => ?_
      simpa using (tendsto_chartCutoff y).mul_const
        ((hermChartPot A y - hermChartPot B y) *
            maDensity (Fin.cons (fun y' => hermChartPot C y' - hermChartPot D y')
              fun i => hermChartPot (T i)) y -
          (hermChartPot C y - hermChartPot D y) *
            maDensity (Fin.cons (fun y' => hermChartPot A y' - hermChartPot B y')
              fun i => hermChartPot (T i)) y)
  have h0 := tendsto_nhds_unique hlim (hCut n A B C D T hA hB hC hD hT)
  rw [integral_sub hF hG] at h0
  linarith
end ChartIbpSymm
end GroundTheory.Heights₂.Heights
