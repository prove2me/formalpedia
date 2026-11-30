-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.plucker_frame_field
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:33.813436+00:00
-- url     : https://prove2.me/submissions/2ca6b56a-4401-4611-bde1-c458bed1e5fe

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_d4.Thm_ColomboGeneralK2_OddPlucker_plucker_frame

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {K : Type*} [Field K] {n : Nat}
    (A : Matrix (Fin 2) (Fin 3) K)
    (B : Matrix (Fin 2) (Fin n) K)
    (C : Matrix (Fin n) (Fin 3) K)
    (D : Matrix (Fin n) (Fin n) K) (hD : D.det ≠ 0) :
    (singletonFrame A B C D 1).det * (pairFrame A B C D 0 2).det =
      (singletonFrame A B C D 0).det * (pairFrame A B C D 1 2).det +
        (singletonFrame A B C D 2).det * (pairFrame A B C D 0 1).det := by
  letI : Invertible D.det := invertibleOfNonzero hD
  letI : Invertible D := Matrix.invertibleOfDetInvertible D
  exact plucker_frame A B C D
end ColomboGeneralK2.OddPlucker
