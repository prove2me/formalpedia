-- Prove2me | solution 2 for APFPaper1.RecordLedger.maintained_eq_kept
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:13.194291+00:00
-- url     : https://prove2.me/submissions/252fd146-44b5-4d51-80c4-bb5c7079b33c

import Definitions.hex_52.hex_17.Def_APFPaper1_RecordLedger
import Mathlib.Data.NNReal.Basic

set_option autoImplicit false

namespace APFPaper1.RecordLedger
end APFPaper1.RecordLedger
open APFPaper1
open APFPaper1.RecordLedger
variable {D P Record : Type*} (L : RecordLedger D P Record)
theorem solution (p : P) : L.maintained p = (↑(L.kept p) : Set Record) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
