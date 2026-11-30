-- Prove2me | solution 1 for N4Code.pairwiseMax_ge_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:27.718309+00:00
-- url     : https://prove2.me/submissions/a1d37eec-9e48-44d9-8722-eb44827c5203

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_77.hex_b1.Thm_N4Code_hammingDist_symm


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) {i j : Fin 4} (hij : i ≠ j) :
    hammingDist (row C i) (row C j) ≤ pairwiseMax C := by
  fin_cases i <;> fin_cases j <;> simp [pairwiseMax, hammingDist_symm] at hij ⊢
end N4Code
