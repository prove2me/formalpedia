-- Prove2me | Theorems.hex_36.hex_cb.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_exists_globalAdeleFilter_mem
-- name    : QEC.Coding.AlgebraicGeometry.GlobalPlace.exists_globalAdeleFilter_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:11:57.940465+00:00
-- url     : https://prove2.me/theorems/36cb9f9b-ca9a-40fd-bc5b-3036b1d4e0f4
-- title:
--   Global Place: exists global Adele Filter mem
-- statement:
--   Every intrinsic adele belongs to some divisor-filtration piece.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Adeles/AdeleSandwich.lean#L137-L142
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Adeles/AdeleSandwich.lean#L137-L142

import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Isomorphisms
import Definitions.hex_21.hex_5f.Def_QEC_Coding_AlgebraicGeometry_Adeles_AdeleEffectiveIncrement
import Definitions.hex_1b.hex_95.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_Genus
import Definitions.hex_f0.hex_81.Def_QEC_Coding_AlgebraicGeometry_Adeles_AdeleSandwich
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open Filter
open scoped Polynomial RatFunc WithZero
noncomputable section
variable (k F : Type*) [Field k] [Finite k] [Field F]
variable [π : Algebra (Polynomial k) F] [ρ : Algebra (RatFunc k) F]
variable [τ : IsScalarTower (Polynomial k) (RatFunc k) F]
variable [φ : _root_.FunctionField k F]
variable [s : Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] QEC.Coding.AlgebraicGeometry.globalAdeleSandwichAlgebra
attribute [local instance] globalAdeleSandwichAlgebra
attribute [local instance] QEC.Coding.AlgebraicGeometry.globalAdeleSandwichScalarTower
attribute [local instance] globalAdeleSandwichScalarTower
open QEC.Coding.AlgebraicGeometry.GlobalPlace
variable [IsFullConstantField k F]
attribute [local instance] QEC.Coding.AlgebraicGeometry.GlobalPlace.globalAdeleSandwichRiemannRochFiniteDimensional
attribute [local instance] globalAdeleSandwichRiemannRochFiniteDimensional
attribute [local instance] QEC.Coding.AlgebraicGeometry.GlobalPlace.globalAdeleSandwichFilterAddCommGroup
attribute [local instance] globalAdeleSandwichFilterAddCommGroup
attribute [local instance] QEC.Coding.AlgebraicGeometry.GlobalPlace.globalAdeleSandwichFilterModule
attribute [local instance] globalAdeleSandwichFilterModule

theorem QEC.Coding.AlgebraicGeometry.GlobalPlace.exists_globalAdeleFilter_mem
    (a : GlobalAdele (k := k) (F := F)) :
    ∃ D : Divisor (GlobalPlace k F),
      a ∈ globalAdeleFilter (k := k) (F := F) D := by sorry
