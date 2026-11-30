-- Prove2me | Theorems.hex_18.hex_8c.Thm_Auto_aux_integrable_singlyCancellativeB2OriginalIntegrand
-- name    : Auto.aux_integrable_singlyCancellativeB2OriginalIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:17.032907+00:00
-- url     : https://prove2.me/theorems/188c37fb-5c6f-5ab9-8eef-e494d5f4434c
-- title:
--   Auto: aux integrable singly Cancellative B2 Original Integrand
-- statement:
--   Absolute integrability of the literal-order B² integrand in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  This supplies the Fubini
--   certificate for the B² calculation in `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4445-L4614
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4445-L4614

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

theorem Auto.aux_integrable_singlyCancellativeB2OriginalIntegrand (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k < n) (rho : KKernel k) (hrho : MemW0 rho)
    (F : SchwartzMap (RealVector n) ℝ) :
    Integrable (aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le rho F) := by sorry
