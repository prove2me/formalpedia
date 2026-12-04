-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.lo_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:08:18.914159+00:00
-- url     : https://prove2.me/submissions/5c5edaaa-6de0-490c-86e1-a2c5d2db07fb

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
variable {r : ℕ}
variable {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
namespace Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
theorem _root_.solution (hP : Formalism.MainNotions.S.IsLoUni P) (i : Fin (r + 1)) :
    P i (Fin.last r) = if i = Fin.last r then 1 else 0 := by
  by_cases hi : i = Fin.last r
  · subst hi
    rw [if_pos rfl]
    exact (hP _ _).2 rfl
  · rw [if_neg hi]
    exact (hP _ _).1 (lt_of_le_of_ne (Fin.le_last i) hi)
end Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
