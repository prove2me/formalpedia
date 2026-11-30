-- Prove2me | Theorems.hex_27.hex_1e.Thm_Auto_blk3_trace
-- name    : Auto.blk3_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T18:43:06.627343+00:00
-- url     : https://prove2.me/theorems/271e0d1e-9c72-484d-9fe7-d251f87875c0
-- title:
--   Auto: blk3 trace
-- statement:
--   The Auto construction uses the blk3 trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L2419-L2422
-- source:
--   https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L2419-L2422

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
omit [DecidableEq ι]

theorem Auto.blk3_trace (X : Matrix (Fin 3) (Fin 3) (Matrix ι ι ℂ)) :
    (blk3 X).trace = (X 0 0).trace + (X 1 1).trace + (X 2 2).trace := by sorry
