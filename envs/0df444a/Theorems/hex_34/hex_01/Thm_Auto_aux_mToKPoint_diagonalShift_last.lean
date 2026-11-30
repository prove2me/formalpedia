-- Prove2me | Theorems.hex_34.hex_01.Thm_Auto_aux_mToKPoint_diagonalShift_last
-- name    : Auto.aux_mToKPoint_diagonalShift_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:55:37.038258+00:00
-- url     : https://prove2.me/theorems/34017f20-15e6-5913-9ea1-a5efd4ce7b48
-- title:
--   Auto: aux m To KPoint diagonal Shift last
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It transports a diagonal shift in the final
--   coordinate through `mToKPoint`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2311-L2327
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2311-L2327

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

theorem Auto.aux_mToKPoint_diagonalShift_last (d : ℕ)
    (z : RealVector (d + 1) × ℝ) (p : RealVector d) (q : ℝ) :
    aux_diagonalShift
      (mToKPoint (d + 1) (by omega) z p)
      (Fin.last d) q =
    mToKPoint (d + 1) (by omega) (z.1, z.2 - q) p := by sorry
