-- Prove2me | Theorems.hex_06.hex_9a.Thm_Auto_aux_measurePreserving_singlyCancellativeA2SourceSquareReorder
-- name    : Auto.aux_measurePreserving_singlyCancellativeA2SourceSquareReorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:53:16.997718+00:00
-- url     : https://prove2.me/theorems/069a64bf-9e8e-59be-8ba7-17b65588a013
-- title:
--   Auto: aux measure Preserving singly Cancellative A2 Source Square Reorder
-- statement:
--   Auxiliary Haar preservation of the six-block A-side rearrangement, used by
--   `aux_memLp_singlyCancellativeCSRawA_of_integrable_source`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5829-L5857
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5829-L5857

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

theorem Auto.aux_measurePreserving_singlyCancellativeA2SourceSquareReorder (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeA2SourceSquareReorder k d) volume volume := by sorry
