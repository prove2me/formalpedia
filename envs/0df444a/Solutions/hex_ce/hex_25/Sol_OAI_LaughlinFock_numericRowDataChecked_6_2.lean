-- Prove2me | solution 2 for OAI.LaughlinFock.numericRowDataChecked_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:57:43.547143+00:00
-- url     : https://prove2.me/submissions/8692ebfe-4915-4191-9892-c56200de026f

import Mathlib
import Definitions.hex_7f.hex_2f.Def_OAIQ084L015
open OAI
open LaughlinFock
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution :
    rowEntryList_6.map (rowToNumeric ⟨6, by decide⟩) = numericRowData_6 := by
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
  | (try unfold rowEntryList_6.map; try unfold rowToNumeric; try unfold decide; first | rfl | ring | abel | norm_num | simp_all | grind)
