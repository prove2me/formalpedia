-- Prove2me | Theorems.hex_03.hex_20.Thm_Auto_aux_eLpNorm_one_singlyCancellativeSliceKernel_le
-- name    : Auto.aux_eLpNorm_one_singlyCancellativeSliceKernel_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:18:01.445407+00:00
-- url     : https://prove2.me/theorems/0320406e-fb8f-52e2-9a3c-c8bdae7c6517
-- title:
--   Auto: aux e Lp Norm one singly Cancellative Slice Kernel le
-- statement:
--   The $L^1$ contraction for the slice kernel.  It bounds the B² factor in
--   Proposition `Auto.singlyCancellativeKernel_memW0`, formalized by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4185-L4203
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4185-L4203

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

theorem Auto.aux_eLpNorm_one_singlyCancellativeSliceKernel_le (k : ℕ)
    (rho : KKernel k) (hrho : MemW0 rho) :
    eLpNorm (aux_singlyCancellativeSliceKernel k rho) 1 volume ≤
      eLpNorm rho 1 volume := by sorry
