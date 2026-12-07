-- Prove2me | solution 2 for Auto.HeatData.dw_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:48.601358+00:00
-- url     : https://prove2.me/submissions/7668f6fa-aab1-42c0-943f-1992aaf82278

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
open Auto
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Auto.HeatData
variable (Hd : HeatData ι) (p σ : Fin 3 → ℝ)
omit [Fintype ι] [DecidableEq ι]
theorem solution (v : Fin 3) : Hd.dw p σ v = fun i => -(Hd.h * gaussianD 1 (σ v) (Hd.u i - p v)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
