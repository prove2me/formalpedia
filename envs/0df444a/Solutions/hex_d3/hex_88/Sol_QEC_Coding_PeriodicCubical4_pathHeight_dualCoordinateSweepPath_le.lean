-- Prove2me | solution 1 for QEC.Coding.PeriodicCubical4.pathHeight_dualCoordinateSweepPath_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:29:39.048474+00:00
-- url     : https://prove2.me/submissions/36bfdf8e-7127-41a7-bc6b-a1ff8df610b1

import Definitions.hex_68.hex_83.Def_QEC_Coding_FourDimensionalToricCode_EnergyBarrierLowerBound
import Definitions.hex_ed.hex_6e.Def_QEC_Coding_FourDimensionalToricCode_MembraneSweep
import Definitions.hex_00.hex_45.Def_QEC_Coding_FourDimensionalToricCode_CoordinateSymmetry
import Theorems.hex_26.hex_a2.Thm_QEC_Coding_PeriodicCubical4_pathHeight_framePath
import Theorems.hex_38.hex_bc.Thm_QEC_Coding_PeriodicCubical4_pathHeight_dualMembraneSweepPath_le


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic StabilizerCode.LocalStabilizerHamiltonian
set_option maxHeartbeats 1000000
namespace QEC.Coding.PeriodicCubical4
theorem _root_.solution
    {L : Nat} [NeZero L] [Fact (1 < L)] (p : Plane) :
    (toricHamiltonian (L := L)).pathHeight
      (dualCoordinateSweepPath (L := L) p) ≤ 64 * L := by
  rw [dualCoordinateSweepPath, pathHeight_framePath]
  exact pathHeight_dualMembraneSweepPath_le 0 0
end QEC.Coding.PeriodicCubical4
