-- Prove2me | solution 2 for Auto.HeatData.Gm_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:34:35.082971+00:00
-- url     : https://prove2.me/submissions/0ae800ef-3f11-48c8-a104-f5b93b1b48f0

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
open Auto.HeatData
variable (Hd : HeatData ι)
theorem solution (β s : ℝ) (p : Fin 3 → ℝ) :
    Gm β 0 s p = gaussian (β * s) (p 0 + p 1 + p 2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
