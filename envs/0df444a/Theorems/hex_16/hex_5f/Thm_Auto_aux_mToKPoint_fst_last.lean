-- Prove2me | Theorems.hex_16.hex_5f.Thm_Auto_aux_mToKPoint_fst_last
-- name    : Auto.aux_mToKPoint_fst_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:28:51.568368+00:00
-- url     : https://prove2.me/theorems/165fd0cd-32de-56e0-8f9b-94f845fcd553
-- title:
--   Auto: aux m To KPoint fst last
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It unfolds the final first coordinate of the
--   `mToKPoint` change of variables.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2222-L2227
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2222-L2227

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

theorem Auto.aux_mToKPoint_fst_last (d : ℕ) (z : RealVector (d + 1) × ℝ)
    (p : RealVector d) :
    (mToKPoint (d + 1) (by omega) z p).1 (Fin.last d) =
      z.1 (Fin.last d) + z.2 - coordinateSum p := by sorry
