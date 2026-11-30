-- Prove2me | Theorems.hex_31.hex_6a.Thm_Auto_aux_finCast_succAbove
-- name    : Auto.aux_finCast_succAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:43.513264+00:00
-- url     : https://prove2.me/theorems/316ad715-45c8-4083-b5b3-d4abcd65d070
-- title:
--   Auto: aux fin Cast succ Above
-- statement:
--   Auxiliary transport of `succAbove` across equal fibre dimensions.  It keeps
--   the finite-coordinate casts local to the A² prism-corner calculation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L982-L986
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L982-L986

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

theorem Auto.aux_finCast_succAbove {a b : ℕ} (e : a = b) (p : Fin (a + 1)) (i : Fin a) :
    Fin.cast (congrArg Nat.succ e) (p.succAbove i) =
      (Fin.cast (congrArg Nat.succ e) p).succAbove (Fin.cast e i) := by sorry
