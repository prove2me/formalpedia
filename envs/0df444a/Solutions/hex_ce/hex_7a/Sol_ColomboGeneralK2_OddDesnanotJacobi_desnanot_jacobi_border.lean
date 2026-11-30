-- Prove2me | solution 1 for ColomboGeneralK2.OddDesnanotJacobi.desnanot_jacobi_border
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:37.60876+00:00
-- url     : https://prove2.me/submissions/296d951f-8635-48c8-961d-1d97d5a8bf9f

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddDesnanotJacobi
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddDesnanotJacobi
theorem _root_.solution {n : Nat}
    (A : Matrix (Fin 2) (Fin 2) R)
    (B : Matrix (Fin 2) (Fin n) R)
    (C : Matrix (Fin n) (Fin 2) R)
    (D : Matrix (Fin n) (Fin n) R) [Invertible D] :
    (Matrix.fromBlocks A B C D).det * D.det =
      (border (A 0 0) (B 0) (fun i => C i 0) D).det *
          (border (A 1 1) (B 1) (fun i => C i 1) D).det -
        (border (A 0 1) (B 0) (fun i => C i 1) D).det *
          (border (A 1 0) (B 1) (fun i => C i 0) D).det := by
  let S : Matrix (Fin 2) (Fin 2) R := A - B * ⅟D * C
  have hmain : (Matrix.fromBlocks A B C D).det = D.det * S.det := by
    simpa [S] using Matrix.det_fromBlocks₂₂ A B C D
  have h00 : (border (A 0 0) (B 0) (fun i => C i 0) D).det = D.det * S 0 0 := by
    rw [border, Matrix.det_fromBlocks₂₂ (fun _ _ : Fin 1 => A 0 0) (fun (_ : Fin 1) j => B 0 j) (fun i (_ : Fin 1) => C i 0) D]
    apply congrArg (fun x => D.det * x)
    rw [Matrix.det_unique]
    simp only [S, Matrix.sub_apply, Matrix.mul_apply]
    rfl
  have h11 : (border (A 1 1) (B 1) (fun i => C i 1) D).det = D.det * S 1 1 := by
    rw [border, Matrix.det_fromBlocks₂₂ (fun _ _ : Fin 1 => A 1 1) (fun (_ : Fin 1) j => B 1 j) (fun i (_ : Fin 1) => C i 1) D]
    apply congrArg (fun x => D.det * x)
    rw [Matrix.det_unique]
    simp only [S, Matrix.sub_apply, Matrix.mul_apply]
    rfl
  have h01 : (border (A 0 1) (B 0) (fun i => C i 1) D).det = D.det * S 0 1 := by
    rw [border, Matrix.det_fromBlocks₂₂ (fun _ _ : Fin 1 => A 0 1) (fun (_ : Fin 1) j => B 0 j) (fun i (_ : Fin 1) => C i 1) D]
    apply congrArg (fun x => D.det * x)
    rw [Matrix.det_unique]
    simp only [S, Matrix.sub_apply, Matrix.mul_apply]
    rfl
  have h10 : (border (A 1 0) (B 1) (fun i => C i 0) D).det = D.det * S 1 0 := by
    rw [border, Matrix.det_fromBlocks₂₂ (fun _ _ : Fin 1 => A 1 0) (fun (_ : Fin 1) j => B 1 j) (fun i (_ : Fin 1) => C i 0) D]
    apply congrArg (fun x => D.det * x)
    rw [Matrix.det_unique]
    simp only [S, Matrix.sub_apply, Matrix.mul_apply]
    rfl
  rw [hmain, h00, h11, h01, h10, Matrix.det_fin_two]
  ring
end ColomboGeneralK2.OddDesnanotJacobi
