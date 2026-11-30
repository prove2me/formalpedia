-- Prove2me | Theorems.hex_1b.hex_34.Thm_Auto_aux_measurePreserving_singlyCancellativeCSFubiniReorder
-- name    : Auto.aux_measurePreserving_singlyCancellativeCSFubiniReorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:23:22.018741+00:00
-- url     : https://prove2.me/theorems/1b34127c-c2bb-5959-bda2-7317941ecb3e
-- title:
--   Auto: aux measure Preserving singly Cancellative CSFubini Reorder
-- statement:
--   The Fubini reassociation is Haar preserving.  This is the change of variables
--   used to expose the outer pairing in
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3916-L3941
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3916-L3941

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

theorem Auto.aux_measurePreserving_singlyCancellativeCSFubiniReorder (n k : ℕ) :
    MeasurePreserving (aux_singlyCancellativeCSFubiniReorder n k) volume volume := by sorry
