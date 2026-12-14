-- Prove2me | solution 3 for OAI.LaughlinFock.numericRowDataChecked_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:58:20.513908+00:00
-- url     : https://prove2.me/submissions/05a3dd04-5db7-4e3c-900e-1270f57a51ed

import Mathlib
import Definitions.hex_7f.hex_2f.Def_OAIQ084L015
import Definitions.hex_ac.hex_c3.Def_OAIQ084L020
open OAI
open LaughlinFock
noncomputable section
open scoped BigOperators Matrix ComplexOrder
theorem solution :
    rowEntryList_7.map (rowToNumeric ⟨7, by decide⟩) = numericRowData_7 := by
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
  | (try unfold rowEntryList_7.map; try unfold rowToNumeric; try unfold decide; first | rfl | ring | abel | norm_num | simp_all | grind)
