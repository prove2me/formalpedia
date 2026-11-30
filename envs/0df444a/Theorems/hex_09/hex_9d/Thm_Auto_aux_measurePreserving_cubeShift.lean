-- Prove2me | Theorems.hex_09.hex_9d.Thm_Auto_aux_measurePreserving_cubeShift
-- name    : Auto.aux_measurePreserving_cubeShift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:08.90133+00:00
-- url     : https://prove2.me/theorems/099d000f-94c7-5938-a644-8f3112f8ff18
-- title:
--   Auto: aux measure Preserving cube Shift
-- statement:
--   Each cube-coordinate map is a Haar-preserving translation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L827-L832
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L827-L832

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_cubeShift (n k : ℕ) (hkn : k ≤ n) (h : Fin k → Fin 2)
    (u : RealVector k) :
    MeasurePreserving (cubeShift n k hkn h u) (volume : Measure (RealVector n)) volume := by sorry
