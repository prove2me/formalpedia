-- Prove2me | solution 2 for OAI.LaughlinFock.numericRowDataChecked_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:57:43.495707+00:00
-- url     : https://prove2.me/submissions/46a0bc9c-46d9-4843-abc3-a7ccc2858d3b

import Mathlib
import Definitions.hex_7f.hex_2f.Def_OAIQ084L015
open OAI
open LaughlinFock
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution :
    rowEntryList_4.map (rowToNumeric ⟨4, by decide⟩) = numericRowData_4 := by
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
  | (try unfold rowEntryList_4.map; try unfold rowToNumeric; try unfold decide; first | rfl | ring | abel | norm_num | simp_all | grind)
