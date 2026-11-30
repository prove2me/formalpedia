-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.d_polyG_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:38:44.204945+00:00
-- url     : https://prove2.me/submissions/c8425f82-fa18-453f-992e-eeb917c7d659

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)}
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution {m m' : V → ℂ} (hm : PolyG m) (hm' : PolyG m') : PolyG (fun y => m y * m' y) := by
  obtain ⟨hc, C, k, hC⟩ := hm
  obtain ⟨hc', C', k', hC'⟩ := hm'
  refine ⟨hc.mul hc', C * C', k + k', fun y => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖m y‖ * ‖m' y‖ ≤ (C * (1 + ‖y‖) ^ k) * (C' * (1 + ‖y‖) ^ k') :=
        mul_le_mul (hC y) (hC' y) (norm_nonneg _) (le_trans (norm_nonneg _) (hC y))
    _ = C * C' * ((1 + ‖y‖) ^ k * (1 + ‖y‖) ^ k') := by ring
end PositivityTheory.jumpWindows.UnitChartOperator
