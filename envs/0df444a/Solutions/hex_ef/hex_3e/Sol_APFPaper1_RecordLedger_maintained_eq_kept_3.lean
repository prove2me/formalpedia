-- Prove2me | solution 3 for APFPaper1.RecordLedger.maintained_eq_kept
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:02:58.709999+00:00
-- url     : https://prove2.me/submissions/7b518919-7d1e-43ff-8c40-cb51709f3465

import Definitions.hex_52.hex_17.Def_APFPaper1_RecordLedger
import Mathlib.Data.NNReal.Basic

set_option autoImplicit false

namespace APFPaper1.RecordLedger
end APFPaper1.RecordLedger
open APFPaper1
open APFPaper1.RecordLedger
variable {D P Record : Type*} (L : RecordLedger D P Record)
theorem solution (p : P) : L.maintained p = (↑(L.kept p) : Set Record) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Record; first | rfl | ring | abel | norm_num | simp_all | grind)
