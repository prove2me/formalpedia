-- Prove2me | Theorems.hex_3c.hex_0b.Thm_Auto_aux_mToKPoint_snd_castSucc
-- name    : Auto.aux_mToKPoint_snd_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:29:11.922507+00:00
-- url     : https://prove2.me/theorems/3c0b2855-7467-52c4-aa80-98aa0cdafcda
-- title:
--   Auto: aux m To KPoint snd cast Succ
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It unfolds a nonfinal second coordinate of the
--   `mToKPoint` change of variables.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2259-L2264
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2259-L2264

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

theorem Auto.aux_mToKPoint_snd_castSucc (d : ℕ) (a : Fin d)
    (z : RealVector (d + 1) × ℝ) (p : RealVector d) :
    (mToKPoint (d + 1) (by omega) z p).2 a.castSucc = p a := by sorry
