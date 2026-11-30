-- Prove2me | Theorems.hex_08.hex_22.Thm_Auto_aux_coordinateSum_doublyCancellativeConstTail
-- name    : Auto.aux_coordinateSum_doublyCancellativeConstTail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:22.168496+00:00
-- url     : https://prove2.me/theorems/0822eb3b-d5f6-4f8a-8e86-e3aa57b63149
-- title:
--   Auto: aux coordinate Sum doubly Cancellative Const Tail
-- statement:
--   Auxiliary evaluation of the coordinate sum of the constant one-dimensional
--   tail.  It is used to show that the raw kernel factor is invariant under the
--   pairing swap.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7845-L7855
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7845-L7855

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

theorem Auto.aux_coordinateSum_doublyCancellativeConstTail (k : ℕ) (t : ℝ) :
    coordinateSum (fun _ : Fin (k + 1 + 1 - (k + 1)) => t) = t := by sorry
