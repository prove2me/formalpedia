-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DefectAverage_proof_38236ccb0ce7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T04:54:59.853452+00:00
-- url     : https://prove2.me/submissions/48d3f3d7-6447-4371-b537-89b036cfc45f

import Mathlib
import Definitions.hex_0a.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsMahler
import Definitions.hex_38.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PDefectAverage
import Theorems.hex_be.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_IsChowFormCycle_ne_zero_b5ee6986b005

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
open MvPolynomial MeasureTheory
namespace GroundTheory.Heights₂.Heights
namespace DefectAverage
theorem _root_.solution (h1 : MahlerAverageSplit.Statement) (h2 : CycleAverage.Statement) :
    DefectAverage.Statement := by
  intro n e δ h Z f hZ
  obtain ⟨hi1, hm1⟩ := h1 n e δ h f hZ.chow.ne_zero hZ.homog
  obtain ⟨hi2, hm2⟩ := h2 n e δ h Z f hZ
  have hi : IntegrableOn (fun v => mahlerDefect h e Z f (nrmv h v)) (ballH h) := by
    unfold mahlerDefect; exact hi1.sub hi2
  refine ⟨hi, ?_⟩
  have hsub : ⨍ v in ballH h, mahlerDefect h e Z f (nrmv h v) =
      (⨍ v in ballH h, mahler h e (specFirst f (nrmv h v))) -
        ⨍ v in ballH h, cycleIntegral h Z e (fsLog h (nrmv h v)) := by
    simp only [setAverage_eq, mahlerDefect]
    rw [integral_sub hi1 hi2, smul_sub]
  rw [hsub, ← hm1, hm2]
  ring
end DefectAverage
end GroundTheory.Heights₂.Heights
