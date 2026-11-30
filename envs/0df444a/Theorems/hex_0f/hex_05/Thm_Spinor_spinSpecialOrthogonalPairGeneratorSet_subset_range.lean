-- Prove2me | Theorems.hex_0f.hex_05.Thm_Spinor_spinSpecialOrthogonalPairGeneratorSet_subset_range
-- name    : Spinor.spinSpecialOrthogonalPairGeneratorSet_subset_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:00:54.725138+00:00
-- url     : https://prove2.me/theorems/0f05a9db-fa94-573d-a026-ab61541c131c
-- title:
--   Spinor: spin Special Orthogonal Pair Generator Set subset range
-- statement:
--   The Spinor construction uses the spin Special Orthogonal Pair Generator Set subset range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1657-L1661
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1657-L1661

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
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]

theorem Spinor.spinSpecialOrthogonalPairGeneratorSet_subset_range :
    spinSpecialOrthogonalPairGeneratorSet (Q := Q) ⊆
      MonoidHom.range (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q)) := by sorry
