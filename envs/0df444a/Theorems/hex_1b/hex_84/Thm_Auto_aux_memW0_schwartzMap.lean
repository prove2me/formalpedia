-- Prove2me | Theorems.hex_1b.hex_84.Thm_Auto_aux_memW0_schwartzMap
-- name    : Auto.aux_memW0_schwartzMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:17:43.302031+00:00
-- url     : https://prove2.me/theorems/1b84d366-1659-5a4a-af84-ebf3146ba4d5
-- title:
--   Auto: aux mem W0 schwartz Map
-- statement:
--   Auxiliary transport of the existing Schwartz-to-Wiener result to the raw
--   finite-coordinate model.  It is needed to apply `cubeBLInequality` to the
--   Schwartz factor in the B² term of Proposition
--   `Auto.singlyCancellativeKernel_memW0`, formalized by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4142-L4154
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4142-L4154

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

theorem Auto.aux_memW0_schwartzMap (n : ℕ) (F : SchwartzMap (RealVector n) ℝ) :
    MemW0 F := by sorry
