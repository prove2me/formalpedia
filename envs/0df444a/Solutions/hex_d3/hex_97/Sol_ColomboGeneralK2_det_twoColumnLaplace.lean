-- Prove2me | solution 1 for ColomboGeneralK2.det_twoColumnLaplace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:44:48.315216+00:00
-- url     : https://prove2.me/submissions/e4d2f05d-523f-4f34-ad1c-b7f1342c3ff5

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.det =
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : Nat) * M i 0 *
        ∑ j : Fin (n + 1), (-1 : R) ^ (j : Nat) * M (i.succAbove j) 1 *
          ((M.submatrix i.succAbove Fin.succ).submatrix j.succAbove Fin.succ).det := by
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.det_succ_column_zero]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one]
end ColomboGeneralK2
