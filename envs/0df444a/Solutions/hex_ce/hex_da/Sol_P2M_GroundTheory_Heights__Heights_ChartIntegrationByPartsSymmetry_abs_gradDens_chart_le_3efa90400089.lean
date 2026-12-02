-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_abs_gradDens_chart_le_3efa90400089
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:29:12.068755+00:00
-- url     : https://prove2.me/submissions/d8124720-283a-42a8-89dd-8fb7afdb188d

import Mathlib
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_c7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartCutoffEnergy
import Definitions.hex_de.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyCocycle
import Definitions.hex_fc.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergySwap
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartCutoffParts
import Theorems.hex_3e.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_contDiff_hermChartPot_of_le_98d5bb553b65
import Theorems.hex_2f.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_levi_hermChartPot_nonneg_836682434819
import Theorems.hex_0f.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_gradDens_chart_nonneg_cd04ceeade9a
import Theorems.hex_ad.hex_7d.Thm_ReciprocityTheory_AnForm_A_gradDensCauchySchwarz_thm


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
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
theorem _root_.solution {T : Fin n → Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℂ} (hT : ∀ i, (T i).PosDef)
    (v w : (Fin (n + 1) → ℂ) → ℝ) (y : Fin (n + 1) → ℂ) :
    |gradDens (fun i => hermChartPot (T i)) v w y| ≤
      Real.sqrt (gradDens (fun i => hermChartPot (T i)) v v y) *
        Real.sqrt (gradDens (fun i => hermChartPot (T i)) w w y) := by
  have hcs := gradDensCauchySchwarz_thm n (fun i => hermChartPot (T i)) v w Set.univ isOpen_univ
    (fun i => (contDiff_hermChartPot_of_le 2 (hT i)).contDiffOn)
    (fun i z _ ξ => levi_hermChartPot_nonneg (hT i) z ξ) y (Set.mem_univ _)
  rw [← Real.sqrt_mul (gradDens_chart_nonneg hT v y)]
  exact Real.abs_le_sqrt hcs
end GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
