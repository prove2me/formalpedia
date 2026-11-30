-- Prove2me | Theorems.hex_06.hex_10.Thm_Auto_aux_singlyCancellativeLiftA2_coordinateSum_newPrismFiber
-- name    : Auto.aux_singlyCancellativeLiftA2_coordinateSum_newPrismFiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:46.20438+00:00
-- url     : https://prove2.me/theorems/0610a3c7-c2d9-4ed0-a42f-08d40f3e5361
-- title:
--   Auto: aux singly Cancellative Lift A2 coordinate Sum new Prism Fiber
-- statement:
--   Auxiliary coordinate-sum normalization for the new prism tail in Proposition
--   `Auto.singlyCancellativeKernel_memW0`, used by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6268-L6281
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6268-L6281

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

theorem Auto.aux_singlyCancellativeLiftA2_coordinateSum_newPrismFiber (k d : ℕ)
    (x : RealVector (d + 1)) :
    coordinateSum (aux_newPrismFiber k d x) = coordinateSum x := by sorry
