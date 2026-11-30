-- Prove2me | Theorems.hex_05.hex_92.Thm_Auto_aux_integrable_doublyCancellativeCSRawFubiniIntegrand
-- name    : Auto.aux_integrable_doublyCancellativeCSRawFubiniIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:13.611083+00:00
-- url     : https://prove2.me/theorems/05927550-35d9-5c70-8e90-cfe311682dfc
-- title:
--   Auto: aux integrable doubly Cancellative CSRaw Fubini Integrand
-- statement:
--   Absolute integrability of the unintegrated raw Fubini form for the
--   doubly-cancellative pairing. It is obtained from the established doubled
--   original-coordinate integrability certificate by the two literal changes of
--   variables above.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8446-L8465
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8446-L8465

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

theorem Auto.aux_integrable_doublyCancellativeCSRawFubiniIntegrand (k : ℕ)
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    Integrable (aux_doublyCancellativeCSRawFubiniIntegrand k rho phi F) := by sorry
