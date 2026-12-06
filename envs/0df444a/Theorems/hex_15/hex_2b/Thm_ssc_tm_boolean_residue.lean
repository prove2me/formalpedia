-- Prove2me | Theorems.hex_15.hex_2b.Thm_ssc_tm_boolean_residue
-- name    : ssc_tm_boolean_residue
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:53.580992+00:00
-- url     : https://prove2.me/theorems/152bf186-0042-50aa-8dda-846e9bd9ea1b
-- title:
--   Genuine TM time and space for the Boolean output record
-- statement:
--   Starting from the truth bit and unary precision P, the record machine halts with the correct P-bit value after exactly 3P plus 4 transitions and uses at most P plus 2 tape cells.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem A.1, encoded Boolean vertex evaluator

import Definitions.hex_60.hex_e6.Def_SscBooleanRecordMachine

theorem ssc_tm_boolean_residue (b : Bool) (k : ℕ) :
    Ssc.HaltsUsing Ssc.booleanRecordMachine (Ssc.bit b::Ssc.unary (k+1)) (fun bits=>bits=b::List.replicate k false)
      (3*(k+1)+4) (k+3) := by sorry
