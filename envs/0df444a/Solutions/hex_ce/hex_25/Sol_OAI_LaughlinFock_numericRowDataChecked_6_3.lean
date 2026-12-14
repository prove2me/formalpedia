-- Prove2me | solution 3 for OAI.LaughlinFock.numericRowDataChecked_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:58:20.463125+00:00
-- url     : https://prove2.me/submissions/c07f639f-0eef-48bb-88db-2b59c1702187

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
