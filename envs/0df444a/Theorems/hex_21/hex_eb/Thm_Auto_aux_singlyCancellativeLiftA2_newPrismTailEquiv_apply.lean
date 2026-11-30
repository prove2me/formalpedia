-- Prove2me | Theorems.hex_21.hex_eb.Thm_Auto_aux_singlyCancellativeLiftA2_newPrismTailEquiv_apply
-- name    : Auto.aux_singlyCancellativeLiftA2_newPrismTailEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:31.294315+00:00
-- url     : https://prove2.me/theorems/21eb6688-42d5-5c69-812b-6f22bf76515a
-- title:
--   Auto: aux singly Cancellative Lift A2 new Prism Tail Equiv apply
-- statement:
--   Auxiliary evaluation rule for the tail-coordinate equivalence used in
--   Proposition `Auto.singlyCancellativeKernel_memW0`, for the proof of
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6235-L6249
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6235-L6249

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

theorem Auto.aux_singlyCancellativeLiftA2_newPrismTailEquiv_apply (k d : ℕ)
    (x : RealVector (d + 1)) :
    aux_singlyCancellativeLiftA2_newPrismTailEquiv k d x = aux_newPrismFiber k d x := by sorry
