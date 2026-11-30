-- Prove2me | Theorems.hex_08.hex_4f.Thm_DirichletTransform_TwoVariable_SecondQuadraticDomain_affine
-- name    : DirichletTransform.TwoVariable.SecondQuadraticDomain.affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:14:28.894414+00:00
-- url     : https://prove2.me/theorems/084f9263-3655-5ecd-9846-8b15a8fc3397
-- title:
--   Second Quadratic Domain: affine
-- statement:
--   The component with positive-real-part square roots is star-shaped about `(1,1)`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Geometry.lean#L87-L106
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Geometry.lean#L87-L106

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.SecondQuadraticDomain.affine {x y : ℂ} (hz : SecondQuadraticDomain x y)
    (hx : 0 < x.re) (hy : 0 < y.re) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    SecondQuadraticDomain (1 - (r : ℂ) + r * x) (1 - (r : ℂ) + r * y) := by sorry
