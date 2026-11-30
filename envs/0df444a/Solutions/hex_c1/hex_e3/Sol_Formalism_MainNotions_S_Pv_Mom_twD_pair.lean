-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.twD_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:45:58.465268+00:00
-- url     : https://prove2.me/submissions/25d39b8a-3147-4038-a1c7-4d82c9f26a7f

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution (i j : Fin (2 * r + k + 1)) (h : i.val + j.val = 2 * r + k) (hi : i.val < r ∨ j.val < r) :
    twD k r i = twD k r j := by
  unfold twD
  rcases hi with hi | hj
  · have hj1 : ¬ j.val < r := by omega
    have hj2 : r + k < j.val := by omega
    rw [if_pos hi, if_neg hj1, if_pos hj2]
    congr 1
    omega
  · have hi1 : ¬ i.val < r := by omega
    have hi2 : r + k < i.val := by omega
    rw [if_neg hi1, if_pos hi2, if_pos hj]
    congr 1
    omega
end Formalism.MainNotions.S.Pv.Mom
