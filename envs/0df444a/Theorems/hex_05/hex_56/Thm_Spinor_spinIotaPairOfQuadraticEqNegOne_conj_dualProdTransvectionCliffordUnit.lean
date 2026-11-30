-- Prove2me | Theorems.hex_05.hex_56.Thm_Spinor_spinIotaPairOfQuadraticEqNegOne_conj_dualProdTransvectionCliffordUnit
-- name    : Spinor.spinIotaPairOfQuadraticEqNegOne_conj_dualProdTransvectionCliffordUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:15:24.894855+00:00
-- url     : https://prove2.me/theorems/05561666-9c69-5fd5-8287-dd15fe2e49dc
-- title:
--   Spinor: spin Iota Pair Of Quadratic Eq Neg One conj dual Prod Transvection Clifford Unit
-- statement:
--   Conjugating the explicit transvection unit by the chosen square-scaling spin element rescales the
--   transvection parameter by the square torus weight. This is the internal Clifford-algebra version of
--   the chosen-line torus action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3531-L3625
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3531-L3625

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem Spinor.spinIotaPairOfQuadraticEqNegOne_conj_dualProdTransvectionCliffordUnit
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (t : Kˣ)
    (δ : Module.Dual K W) (hδ : δ w = 0) :
    let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
    let s : spinGroup Qd :=
      spinIotaPairOfQuadraticEqNegOne (Q := Qd)
        (-(((t : K)⁻¹) • f), (t : K) • w) (-f, w)
        (by simpa [Qd, QuadraticForm.dualProd, hf])
        (by simpa [Qd, QuadraticForm.dualProd, hf])
    spinConjAlgEquiv (Q := Qd) s
        (((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
            (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd)) =
      (((dualProdTransvectionCliffordUnit (K := K) (W := W) (((t : K) ^ 2) • δ) w
          (by simpa [smul_eq_mul, hδ]) : (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd)) := by sorry
