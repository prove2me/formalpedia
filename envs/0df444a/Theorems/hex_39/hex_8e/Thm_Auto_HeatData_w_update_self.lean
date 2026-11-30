-- Prove2me | Theorems.hex_39.hex_8e.Thm_Auto_HeatData_w_update_self
-- name    : Auto.HeatData.w_update_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T18:27:50.810286+00:00
-- url     : https://prove2.me/theorems/398eca2a-6255-4019-81f9-88309e0e43a0
-- title:
--   Heat Data: w update self
-- statement:
--   The Heat Data construction uses the w update self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3203-L3205
-- source:
--   https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3203-L3205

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

theorem Auto.HeatData.w_update_self (v : Fin 3) (q : ℝ) :
    Hd.w (Function.update p v q) σ v = gweight Hd.u Hd.h (σ v) q := by sorry
