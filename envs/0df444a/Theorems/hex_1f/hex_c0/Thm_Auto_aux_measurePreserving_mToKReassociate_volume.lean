-- Prove2me | Theorems.hex_1f.hex_c0.Thm_Auto_aux_measurePreserving_mToKReassociate_volume
-- name    : Auto.aux_measurePreserving_mToKReassociate_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:31:43.201132+00:00
-- url     : https://prove2.me/theorems/1fc09940-58a7-5768-b30a-8e447c410c1a
-- title:
--   Auto: aux measure Preserving m To KReassociate volume
-- statement:
--   The volume-form version of the reassociation map, for composing affine coordinate changes.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L108-L115
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L108-L115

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

theorem Auto.aux_measurePreserving_mToKReassociate_volume (k : ℕ) :
    MeasurePreserving (aux_mToKReassociate k) volume volume := by sorry
