-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cp_glueRegularised_hyp_a97bbbf0d2d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:44:44.635219+00:00
-- url     : https://prove2.me/submissions/829c91a2-5a4e-4268-bf21-4961b3fe0462

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine
import Theorems.hex_40.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_sChart_norm_le_of_closure_8523e8a6615e
import Theorems.hex_86.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpCutoff_a04a19ea4f96
import Theorems.hex_34.hex_24.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpReg_phReg_b3d7bf8771b0
import Theorems.hex_d9.hex_5f.Thm_ReciprocityTheory_AnForm_A_mollifierInhabit_thm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff
open GroundTheory.Heights₂.Heights (CP)
open ReciprocityTheory.AnForm.A (IsPsh polyMax Mollifier molli coordDiv limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsCompatChart)
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
namespace GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
theorem _root_.solution : ∃ (ρ : Mollifier 1) (Cη : ℝ),
    cpReg.IsCutoffFamily cpEta Cη ∧ (0 : ℝ) < 1 / 16 ∧ (0 : ℝ) < 1 ∧
    (∀ j, ∀ x ∈ closure (cpReg.mid j), closedBall (cpReg.chart j x) (1 / 16) ⊆ (cpReg.chart j).target) ∧
    (∀ j k, ∀ x ∈ cpReg.mid j ∩ cpReg.mid k,
      |cpReg.phReg ρ 0 (1 / 16) j x - cpReg.phReg ρ 0 (1 / 16) k x| ≤ 1) := by
  obtain ⟨ρ⟩ := ReciprocityTheory.AnForm.A.mollifierInhabit_thm 1
  obtain ⟨Cη, hη⟩ := cpCutoff
  refine ⟨ρ, Cη, hη, by norm_num, by norm_num, fun j x hx y hy => ?_, fun j k x _ => ?_⟩
  · have h := (sChart_norm_le_of_closure j x hx).2
    show y ∈ ball 0 1
    rw [mem_ball_zero_iff]
    have h1 : ‖y‖ ≤ ‖y - sChart j x‖ + ‖sChart j x‖ := norm_le_norm_sub_add y (sChart j x)
    have h2 : ‖y - sChart j x‖ ≤ 1 / 16 := by rw [← dist_eq_norm]; exact hy
    show ‖y‖ < 1
    linarith
  · rw [cpReg_phReg, cpReg_phReg]
    norm_num
end GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
