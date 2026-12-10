-- Prove2me | solution 1 for ZNReflectionPositivity.transfer_matrix_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:25:36.933855+00:00
-- url     : https://prove2.me/submissions/08c68dba-2288-4d72-9837-783b36cb83de

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (n : Nat) (D : Fin n → Int) (K : Fin n → Fin n → Int)
    (hK : ∀ x y, K x y = K y x) (x y : Fin n) :
    D x * K x y * D y = D y * K y x * D x := by
  rw [hK x y]; grind
