-- Prove2me | solution 3 for Auto.HeatData.ddw_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:25.896537+00:00
-- url     : https://prove2.me/submissions/bd759663-e228-45ac-af87-c006899b25e2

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
theorem solution (v : Fin 3) : Hd.ddw p σ v = fun i => Hd.h * gaussianD 2 (σ v) (Hd.u i - p v) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Hd.ddw; try unfold Hd.h; try unfold gaussianD; first | rfl | simp_all | ring | omega | grind | aesop)
