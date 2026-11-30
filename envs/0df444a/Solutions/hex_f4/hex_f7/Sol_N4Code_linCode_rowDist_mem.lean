-- Prove2me | solution 1 for N4Code.linCode_rowDist_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:46.162436+00:00
-- url     : https://prove2.me/submissions/6261ee5a-4f8f-44f1-8468-398bdf16f586

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_06.hex_f1.Thm_N4Code_linCode_hDist_01
import Theorems.hex_0a.hex_47.Thm_N4Code_linCode_hDist_02
import Theorems.hex_fa.hex_e0.Thm_N4Code_linCode_hDist_03
import Theorems.hex_a9.hex_79.Thm_N4Code_linCode_hDist_12
import Theorems.hex_cf.hex_7c.Thm_N4Code_linCode_hDist_13
import Theorems.hex_09.hex_8d.Thm_N4Code_linCode_hDist_23
import Theorems.hex_77.hex_b1.Thm_N4Code_hammingDist_symm


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n a b c : ℕ} (hsum : a + b + c = n) {i j : Fin 4} (hij : i ≠ j) :
    hammingDist (row (linCode a b c hsum) i) (row (linCode a b c hsum) j) = a + b ∨
    hammingDist (row (linCode a b c hsum) i) (row (linCode a b c hsum) j) = a + c ∨
    hammingDist (row (linCode a b c hsum) i) (row (linCode a b c hsum) j) = b + c := by
  fin_cases i <;> fin_cases j
  · exfalso; exact hij rfl
  · right; right; exact linCode_hDist_01 hsum
  · right; left; exact linCode_hDist_02 hsum
  · left; exact linCode_hDist_03 hsum
  · right; right; rw [hammingDist_symm]; exact linCode_hDist_01 hsum
  · exfalso; exact hij rfl
  · left; exact linCode_hDist_12 hsum
  · right; left; exact linCode_hDist_13 hsum
  · right; left; rw [hammingDist_symm]; exact linCode_hDist_02 hsum
  · left; rw [hammingDist_symm]; exact linCode_hDist_12 hsum
  · exfalso; exact hij rfl
  · right; right; exact linCode_hDist_23 hsum
  · left; rw [hammingDist_symm]; exact linCode_hDist_03 hsum
  · right; left; rw [hammingDist_symm]; exact linCode_hDist_13 hsum
  · right; right; rw [hammingDist_symm]; exact linCode_hDist_23 hsum
  · exfalso; exact hij rfl
end N4Code
