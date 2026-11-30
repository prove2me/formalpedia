-- Prove2me | Theorems.hex_34.hex_e4.Thm_ColomboGeneralK2_OddDesnanotJacobi_desnanot_jacobi_border_field
-- name    : ColomboGeneralK2.OddDesnanotJacobi.desnanot_jacobi_border_field
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:37:35.04752+00:00
-- url     : https://prove2.me/theorems/34e4a3f2-5cc4-5810-bd06-b64293177e7d
-- title:
--   Odd Desnanot Jacobi: desnanot jacobi border field
-- statement:
--   Field-valued interface for condensation applications: a nonzero middle
--   determinant supplies the invertibility instance required by the Schur
--   complement proof.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDesnanotJacobi.lean#L77-L89
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDesnanotJacobi.lean#L77-L89

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddDesnanotJacobi
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddDesnanotJacobi.desnanot_jacobi_border_field {K : Type*} [Field K] {n : Nat}
    (A : Matrix (Fin 2) (Fin 2) K)
    (B : Matrix (Fin 2) (Fin n) K)
    (C : Matrix (Fin n) (Fin 2) K)
    (D : Matrix (Fin n) (Fin n) K) (hD : D.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det * D.det =
      (border (A 0 0) (B 0) (fun i => C i 0) D).det *
          (border (A 1 1) (B 1) (fun i => C i 1) D).det -
        (border (A 0 1) (B 0) (fun i => C i 1) D).det *
          (border (A 1 0) (B 1) (fun i => C i 0) D).det := by sorry
