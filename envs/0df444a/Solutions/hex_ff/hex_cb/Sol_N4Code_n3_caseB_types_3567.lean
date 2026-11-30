-- Prove2me | solution 1 for N4Code.n3_caseB_types_3567
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:08.160028+00:00
-- url     : https://prove2.me/submissions/7a6594cf-fe81-4e3f-990d-5abb8ee57855

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_01.hex_5d.Thm_N4Code_n3_columns17_total
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h1 : count C 1 = 0) (h2 : count C 2 = 0) (h4 : count C 4 = 0) (t : Fin 3) :
    colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 ∨ colVal (C t) = 7 := by
  have h17 := n3_columns17_total C hcols
  have htot3567 : totalCounts C ({3, 5, 6, 7} : Finset ℕ) = 3 := by
    unfold totalCounts
    simp [Finset.sum_insert]
    unfold totalCounts at h17
    simp [Finset.sum_insert] at h17
    omega
  simpa [Finset.mem_insert, Finset.mem_singleton] using
    (colVal_mem_of_totalCounts C ({3, 5, 6, 7} : Finset ℕ) htot3567 t)
end N4Code
