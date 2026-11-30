-- Prove2me | Theorems.hex_10.hex_da.Thm_Auto_aux_memW0_doublyCancellativeCSExpandedKernel
-- name    : Auto.aux_memW0_doublyCancellativeCSExpandedKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:34.261621+00:00
-- url     : https://prove2.me/theorems/10da885d-0b14-5224-99b9-51f76d8cbe6e
-- title:
--   Auto: aux mem W0 doubly Cancellative CSExpanded Kernel
-- statement:
--   Auxiliary lemma for Proposition `Auto.doublyCancellativeKernel_memW0`
--   and `doublyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6964-L7000
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6964-L7000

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

theorem Auto.aux_memW0_doublyCancellativeCSExpandedKernel (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (aux_doublyCancellativeCSExpandedKernel k rho phi) := by sorry
