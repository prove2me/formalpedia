-- Prove2me | Theorems.hex_15.hex_0b.Thm_Auto_aux_measurable_singlyCancellativeAProductFiber
-- name    : Auto.aux_measurable_singlyCancellativeAProductFiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:56.719017+00:00
-- url     : https://prove2.me/theorems/150b6376-7776-47ab-9a59-f7172d7e74ec
-- title:
--   Auto: aux measurable singly Cancellative AProduct Fiber
-- statement:
--   Auxiliary measurability of the nonzero prism-coordinate product in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `aux_measurable_singlyCancellativeWeightedAIntegrand`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5552-L5575
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5552-L5575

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

theorem Auto.aux_measurable_singlyCancellativeAProductFiber (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Measurable (fun q : aux_singlyCancellativeCSPairingSpace n k × ℝ =>
      aux_singlyCancellativeAProduct n k hk hkn F q.1.1 q.2 q.1.2.2) := by sorry
