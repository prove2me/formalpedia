-- Prove2me | solution 1 for N4Code.row_of_two_columns
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:12.459245+00:00
-- url     : https://prove2.me/submissions/c34f954e-baa4-4c9c-9eba-5ad18c771294

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C : Code n} {t : Fin n} (colA colB : Column)
    (ht : C t = colA) (hall : ∀ u : Fin n, u ≠ t → C u = colB) (j : Fin 4) :
    row C j = fun u => if u = t then colBit j colA else colBit j colB := by
  funext u
  by_cases hu : u = t
  · subst u
    simp [row, ht]
  · simp [row, hall u hu, hu]
end N4Code
