-- Prove2me | solution 2 for Auto.measurable_gaussian_toNNReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:50.232591+00:00
-- url     : https://prove2.me/submissions/29b9f968-5ee0-4550-af6d-892baad9f20b

module
public import Mathlib
public import Definitions.hex_68.hex_93.Def_Triangular_Defs
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
set_option autoImplicit true
@[expose] public section
public section
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology Real
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology Real
open Auto
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution (τ : ℝ) : Measurable fun d => (gaussian τ d).toNNReal := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold gaussian; try unfold toNNReal; first | fun_prop | continuity | measurability | simp_all | aesop)
