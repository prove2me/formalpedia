-- Prove2me | Theorems.hex_1b.hex_0a.Thm_Auto_aux_singlyCancellativeBaseIntegral_eq_rawPairing
-- name    : Auto.aux_singlyCancellativeBaseIntegral_eq_rawPairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:58.377134+00:00
-- url     : https://prove2.me/theorems/1b0a7151-fbed-5ca5-a4c0-f3d6b12f7e1f
-- title:
--   Auto: aux singly Cancellative Base Integral eq raw Pairing
-- statement:
--   The exact base-integral to outer-pairing Fubini identity in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  This is the direct input to
--   the finite weighted Cauchy--Schwarz estimate in
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4083-L4111
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4083-L4111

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

theorem Auto.aux_singlyCancellativeBaseIntegral_eq_rawPairing (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    (∫ p : (RealVector k × RealVector k) × (ℝ × (ℝ × RealVector (n - k))),
      aux_singlyCancellativeBaseIntegrand n k hk hkn rho phi F p) =
    ∫ p : aux_singlyCancellativeCSPairingSpace n k,
      aux_singlyCancellativeCSRawR n k rho p *
        aux_singlyCancellativeCSRawA n k hk hkn phi F p *
          aux_singlyCancellativeCSRawB n k hk hkn F p := by sorry
