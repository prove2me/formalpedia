-- Prove2me | Theorems.hex_2a.hex_1b.Thm_Auto_aux_doublyCancellativeCSRawFubiniIntegral_apply
-- name    : Auto.aux_doublyCancellativeCSRawFubiniIntegral_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:00.02003+00:00
-- url     : https://prove2.me/theorems/2a1b695a-8e14-59fe-95a5-8fcdb07c19a7
-- title:
--   Auto: aux doubly Cancellative CSRaw Fubini Integral apply
-- statement:
--   The `r`-fibre integral of the raw Fubini integrand is the source-side raw
--   pairing integrand.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8486-L8505
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8486-L8505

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

theorem Auto.aux_doublyCancellativeCSRawFubiniIntegral_apply (k : ℕ)
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) :
    (∫ r : ℝ, aux_doublyCancellativeCSRawFubiniIntegrand k rho phi F (p, r)) =
      aux_doublyCancellativeCSRawSourceIntegrand k rho phi F p := by sorry
