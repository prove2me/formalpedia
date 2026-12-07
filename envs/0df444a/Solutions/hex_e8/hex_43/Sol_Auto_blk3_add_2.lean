-- Prove2me | solution 2 for Auto.blk3_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:40:29.95788+00:00
-- url     : https://prove2.me/submissions/5c6ca501-ee5f-429e-9469-a6ca59710903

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
open Auto
noncomputable section
attribute [local instance] Auto._p2m_local_instance_5846efa9ac_1611
attribute [local instance] Auto._p2m_local_instance_5846efa9ac_1612
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] [Fintype ι]
theorem solution (X Y : Matrix (Fin 3) (Fin 3) (Matrix ι ι ℂ)) :
    blk3 (X + Y) = blk3 X + blk3 Y := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
