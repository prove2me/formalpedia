-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.e_rap_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:41:48.940219+00:00
-- url     : https://prove2.me/submissions/d9c39f88-2cb9-4b81-9e98-5f44104dfe2a

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {V : Type}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution {E : Type} [NormedAddCommGroup E] {f : V → E} (hf : Rap f) (k : ℕ) :
    Rap (fun y => (1 + ‖y‖) ^ k * ‖f y‖) := by
  refine ⟨((continuous_const.add continuous_norm).pow k).mul hf.1.norm, fun N => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 (N + k)
  refine ⟨C, fun y => ?_⟩
  have h0 : 0 ≤ 1 + ‖y‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc, ← pow_add]
  exact hC y
end PositivityTheory.jumpWindows.UnitChartOperator
