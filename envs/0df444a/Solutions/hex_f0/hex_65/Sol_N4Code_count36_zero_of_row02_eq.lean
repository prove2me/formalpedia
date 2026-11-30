-- Prove2me | solution 1 for N4Code.count36_zero_of_row02_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:21.670507+00:00
-- url     : https://prove2.me/submissions/299ce984-706a-4774-a273-7e4db4198250

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_15.hex_cf.Thm_N4Code_colBit_eq_testBit
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (_htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h : row0 C = row2 C) : count C 3 = 0 ∧ count C 6 = 0 := by
  constructor
  · by_contra h3
    have hp : 1 ≤ count C 3 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h3)
    rcases exists_col_of_colVal C 3 hp with ⟨u, hu⟩
    have htu : row0 C u = row2 C u := congrFun h u
    have hb0 : row0 C u = false := by
      change colBit ⟨0, by decide⟩ (C u) = false
      rw [colBit_eq_testBit, hu]
      decide
    have hb2 : row2 C u = true := by
      change colBit ⟨2, by decide⟩ (C u) = true
      rw [colBit_eq_testBit, hu]
      decide
    rw [hb0, hb2] at htu
    exact Bool.noConfusion htu
  · by_contra h6
    have hp : 1 ≤ count C 6 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h6)
    rcases exists_col_of_colVal C 6 hp with ⟨u, hu⟩
    have htu : row0 C u = row2 C u := congrFun h u
    have hb0 : row0 C u = false := by
      change colBit ⟨0, by decide⟩ (C u) = false
      rw [colBit_eq_testBit, hu]
      decide
    have hb2 : row2 C u = true := by
      change colBit ⟨2, by decide⟩ (C u) = true
      rw [colBit_eq_testBit, hu]
      decide
    rw [hb0, hb2] at htu
    exact Bool.noConfusion htu
end N4Code
