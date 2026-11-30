-- Prove2me | Theorems.hex_1d.hex_51.Thm_Auto_aux_measurePreserving_singlyCancellativeLiftA2_newPrismTailEquiv
-- name    : Auto.aux_measurePreserving_singlyCancellativeLiftA2_newPrismTailEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:10.860996+00:00
-- url     : https://prove2.me/theorems/1d51bd10-81ef-50fc-b48d-94bd0be004b9
-- title:
--   Auto: aux measure Preserving singly Cancellative Lift A2 new Prism Tail Equiv
-- statement:
--   Auxiliary Haar-measure preservation for the tail-coordinate equivalence in
--   Proposition `Auto.singlyCancellativeKernel_memW0`; this supports the
--   coordinate transport in `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6256-L6261
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6256-L6261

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

theorem Auto.aux_measurePreserving_singlyCancellativeLiftA2_newPrismTailEquiv
    (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeLiftA2_newPrismTailEquiv k d) volume volume := by sorry
