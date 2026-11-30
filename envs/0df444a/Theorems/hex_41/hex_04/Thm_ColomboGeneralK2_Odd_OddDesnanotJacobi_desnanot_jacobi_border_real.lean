-- Prove2me | Theorems.hex_41.hex_04.Thm_ColomboGeneralK2_Odd_OddDesnanotJacobi_desnanot_jacobi_border_real
-- name    : ColomboGeneralK2.Odd.OddDesnanotJacobi.desnanot_jacobi_border_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:48:07.619717+00:00
-- url     : https://prove2.me/theorems/410497cb-240b-54b2-b44b-3fec30b3f8e1
-- title:
--   Odd Desnanot Jacobi: desnanot jacobi border real
-- statement:
--   Desnanot--Jacobi for real bordered matrices, with no nonsingularity
--   assumption on the middle block.  We perturb the middle block by `t I`.  Its
--   determinant is a nonzero polynomial in `t`, so the explicit injective sequence
--   `1/(k+1)` avoids its roots eventually; continuity then removes the
--   perturbation.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindowDJ.lean#L30-L124
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindowDJ.lean#L30-L124

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open Matrix Polynomial
open ColomboGeneralK2.OddDesnanotJacobi
open ColomboGeneralK2.OddPlucker
open ColomboGeneralK2.Odd.OddDesnanotJacobi

theorem ColomboGeneralK2.Odd.OddDesnanotJacobi.desnanot_jacobi_border_real {n : Nat}
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin 2) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks A B C D).det * D.det =
      (border (A 0 0) (B 0) (fun i ↦ C i 0) D).det *
          (border (A 1 1) (B 1) (fun i ↦ C i 1) D).det -
        (border (A 0 1) (B 0) (fun i ↦ C i 1) D).det *
          (border (A 1 0) (B 1) (fun i ↦ C i 0) D).det := by sorry
