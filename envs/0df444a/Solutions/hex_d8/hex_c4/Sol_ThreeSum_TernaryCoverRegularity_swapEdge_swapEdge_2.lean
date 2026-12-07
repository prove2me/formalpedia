-- Prove2me | solution 2 for ThreeSum.TernaryCoverRegularity.swapEdge_swapEdge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:33:55.23377+00:00
-- url     : https://prove2.me/submissions/a6d12dba-f677-41cc-a932-63014b7febfd

import Definitions.hex_83.hex_52.Def_Submission_ThreeSum_TernaryCoverLocal
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic
import Definitions.hex_8f.hex_c6.Def_Submission_ThreeSum_TernaryCoverRegularity
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryCoverRegularity
open Finset TernaryJointType TernaryCoverLocal
variable {L : ℕ}
theorem solution {α π : DigitType} (e : LocalEdge L α π) :
    swapEdge (swapEdge e) = e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
