-- Prove2me | Theorems.hex_11.hex_4f.Thm_Spinor_dualProdLineSquareScalingSubgroup_eq_top_of_square_surjective
-- name    : Spinor.dualProdLineSquareScalingSubgroup_eq_top_of_square_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:52.82123+00:00
-- url     : https://prove2.me/theorems/114f7f3c-4568-5063-a038-3c65836953f3
-- title:
--   Spinor: dual Prod Line Square Scaling Subgroup eq top of square surjective
-- statement:
--   If every unit is a square, then the split-line pair generators do generate `SO(1,1)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4251-L4260
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4251-L4260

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

theorem Spinor.dualProdLineSquareScalingSubgroup_eq_top_of_square_surjective
    (hsq : Function.Surjective (powMonoidHom (α := Kˣ) 2)) :
    dualProdLineSquareScalingSubgroup (K := K) = ⊤ := by sorry
