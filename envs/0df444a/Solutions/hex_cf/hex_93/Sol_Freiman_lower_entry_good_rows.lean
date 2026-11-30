-- Prove2me | solution 1 for Freiman.lower_entry_good_rows
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T13:05:24.082374+00:00
-- url     : https://prove2.me/submissions/48e87de3-c8cc-49ca-91cc-28d5683fbd6f

import Theorems.hex_14.hex_72.Thm_Freiman_lower_entry_row_application
import Theorems.hex_49.hex_aa.Thm_Freiman_lower_initial_word_fraction
import Theorems.hex_31.hex_19.Thm_Freiman_lower_initial_matrix_bottom
import Theorems.hex_56.hex_28.Thm_Freiman_lower_entry_good_parities
import Theorems.hex_5a.hex_2c.Thm_Freiman_lower_entry_good_arithmetic_threeEven
import Theorems.hex_5a.hex_b9.Thm_Freiman_lower_entry_good_arithmetic_threeOdd
import Theorems.hex_b3.hex_49.Thm_Freiman_lower_entry_good_arithmetic_twoOdd
import Definitions.hex_72.hex_33.Def_Freiman_lowerInitialEntry
import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Freiman

theorem solution (c : LowerEntryClass) (p : LowerPair) (hc : lowerEntryContext c p)
    (hd : lowerEntryDomain p) : lowerEntryRowsHold p (lowerEntryGoodRows c) := by
  intro e he
  apply lower_entry_row_application lower_initial_word_fraction lower_initial_matrix_bottom p e hd
    (lower_entry_good_parities c p hc e he)
  cases c
  · exact lower_entry_good_arithmetic_threeEven e he
  · exact lower_entry_good_arithmetic_threeOdd e he
  · exact lower_entry_good_arithmetic_twoOdd e he

