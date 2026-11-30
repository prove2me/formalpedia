-- Prove2me | Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
-- name    : Spinor.coe_basisTransvectionSpinOfDistinctAux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:00:54.566133+00:00
-- url     : https://prove2.me/theorems/1b848929-d91d-51ac-a3c4-d9f63f4f4d11
-- title:
--   Spinor: coe basis Transvection Spin Of Distinct Aux
-- statement:
--   The Spinor construction uses the coe basis Transvection Spin Of Distinct Aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5207-L5215
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5207-L5215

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
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.coe_basisTransvectionSpinOfDistinctAux
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K)
    {k : ι} (hki : k ≠ t.i) (hkj : k ≠ t.j) :
    ((basisTransvectionSpinOfDistinctAux (K := K) (W := W) b t hki hkj :
      spinGroup (QuadraticForm.dualProd K W)) :
      CliffordAlgebra (QuadraticForm.dualProd K W)) =
      basisTransvectionCliffordUnit (K := K) (W := W) b t := by sorry

attribute [defeq] Spinor.coe_basisTransvectionSpinOfDistinctAux
