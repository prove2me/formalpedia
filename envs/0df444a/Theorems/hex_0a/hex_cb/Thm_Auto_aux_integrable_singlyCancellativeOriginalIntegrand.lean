-- Prove2me | Theorems.hex_0a.hex_cb.Thm_Auto_aux_integrable_singlyCancellativeOriginalIntegrand
-- name    : Auto.aux_integrable_singlyCancellativeOriginalIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:42:40.798409+00:00
-- url     : https://prove2.me/theorems/0acb473e-d846-5765-938c-9309fed7fb7b
-- title:
--   Auto: aux integrable singly Cancellative Original Integrand
-- statement:
--   Absolute integrability of the original-coordinate raw integrand.  This is the
--   Fubini certificate used for the manuscript's direct `(y,t,r,x)` expansion in
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3580-L3603
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3580-L3603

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

theorem Auto.aux_integrable_singlyCancellativeOriginalIntegrand (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F) := by sorry
