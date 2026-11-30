-- Prove2me | solution 1 for PositivityTheory.KReal.rai_rai
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T05:04:48.260423+00:00
-- url     : https://prove2.me/submissions/57dd4bc5-6d08-4cf2-bdb0-3b1bda6b98ab

import Mathlib
import Definitions.hex_28.hex_e4.Def_Formalism_PeriodIntegrals_JointBlockShapes_JointShape
import Definitions.hex_ed.hex_24.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_FockAct1FockAct2Commute
import Theorems.hex_17.hex_6c.Thm_PositivityTheory_KReal_pd_pd
import Theorems.hex_07.hex_14.Thm_PositivityTheory_KReal_mx_mx
import Theorems.hex_a0.hex_7e.Thm_PositivityTheory_KReal_pd_mx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial FockH1Action
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (a b : Ln p q r s) : raiB a * raiB b = raiB b * raiB a := by
  unfold raiB
  by_cases ha : linePos a = true <;> by_cases hb : linePos b = true
  · simp only [ha, hb, if_true]; exact mx_mx a b
  · have hne : b ≠ a := fun h => hb (h ▸ ha)
    rw [if_pos ha, if_neg hb, mul_neg, neg_mul, pd_mx, if_neg hne, add_zero]
  · have hne : a ≠ b := fun h => ha (h ▸ hb)
    rw [if_neg ha, if_pos hb, mul_neg, neg_mul, pd_mx, if_neg hne, add_zero]
  · rw [if_neg ha, if_neg hb, neg_mul_neg, neg_mul_neg, pd_pd]
end PositivityTheory.KReal
