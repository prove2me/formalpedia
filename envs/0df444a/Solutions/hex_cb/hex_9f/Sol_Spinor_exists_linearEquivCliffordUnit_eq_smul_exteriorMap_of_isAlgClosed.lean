-- Prove2me | solution 1 for Spinor.exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:39:19.451355+00:00
-- url     : https://prove2.me/submissions/af33caad-60f7-4cfe-83d1-b16873cb70e1

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
import Theorems.hex_94.hex_a8.Thm_Spinor_units_square_surjective_of_isAlgClosed
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_24.hex_18.Thm_Spinor_exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_square_surjective


set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
variable [IsAlgClosed K]
namespace Spinor
theorem _root_.solution
    [FiniteDimensional K V] {W : Submodule K V} [FiniteDimensional K W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) :
    ∃ (u : Kˣ) (x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ),
      LinearEquiv.det e = u ^ 2 ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) ∧
      splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (-(1 / (u : K) : K)) •
          (ExteriorAlgebra.map ((e : W →ₗ[K] W))).toLinearMap :=
  exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_square_surjective
    (K := K) (V := V) (hsq := units_square_surjective_of_isAlgClosed (K := K)) b i e
end Spinor
