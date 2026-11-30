-- Prove2me | Theorems.hex_2b.hex_80.Thm_Auto_aux_mToKPoint_fst_castSucc
-- name    : Auto.aux_mToKPoint_fst_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:29:05.95879+00:00
-- url     : https://prove2.me/theorems/2b809324-9dc2-5524-8034-62ba26b1ea4b
-- title:
--   Auto: aux m To KPoint fst cast Succ
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It unfolds a nonfinal first coordinate of the
--   `mToKPoint` change of variables.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2246-L2252
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2246-L2252

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_mToKPoint_fst_castSucc (d : ℕ) (a : Fin d)
    (z : RealVector (d + 1) × ℝ) (p : RealVector d) :
    (mToKPoint (d + 1) (by omega) z p).1 a.castSucc =
      z.1 a.castSucc + p a := by sorry
