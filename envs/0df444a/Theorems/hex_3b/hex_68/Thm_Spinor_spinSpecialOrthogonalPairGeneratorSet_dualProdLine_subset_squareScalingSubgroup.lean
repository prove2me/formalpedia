-- Prove2me | Theorems.hex_3b.hex_68.Thm_Spinor_spinSpecialOrthogonalPairGeneratorSet_dualProdLine_subset_squareScalingSubgroup
-- name    : Spinor.spinSpecialOrthogonalPairGeneratorSet_dualProdLine_subset_squareScalingSubgroup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:43.948678+00:00
-- url     : https://prove2.me/theorems/3b683299-7673-5d5f-9e14-0bd13bc2adb1
-- title:
--   Spinor: spin Special Orthogonal Pair Generator Set dual Prod Line subset square Scaling Subgroup
-- statement:
--   On the split hyperbolic line, every canonical pair generator is a square scaling.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4206-L4213
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4206-L4213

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
variable {K : Type*} [Field K] [Invertible (2 : K)]

theorem Spinor.spinSpecialOrthogonalPairGeneratorSet_dualProdLine_subset_squareScalingSubgroup :
    spinSpecialOrthogonalPairGeneratorSet (Q := QuadraticForm.dualProd K K) ⊆
      dualProdLineSquareScalingSubgroup (K := K) := by sorry
