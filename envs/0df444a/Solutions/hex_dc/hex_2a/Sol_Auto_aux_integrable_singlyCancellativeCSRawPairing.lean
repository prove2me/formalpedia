-- Prove2me | solution 1 for Auto.aux_integrable_singlyCancellativeCSRawPairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:11:00.644836+00:00
-- url     : https://prove2.me/submissions/a0602a1c-ace6-460a-9a7d-9761439f55c9

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_78.hex_47.Thm_Auto_aux_singlyCancellativeCSRawIntegral_apply
public import Theorems.hex_ce.hex_a7.Thm_Auto_aux_integrable_singlyCancellativeCSFubiniIntegrand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho) (phi : ℝ → ℝ)
    (hphi : MemW0 phi) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (fun p : aux_singlyCancellativeCSPairingSpace n k =>
      aux_singlyCancellativeCSRawR n k rho p *
        aux_singlyCancellativeCSRawA n k hk hkn phi F p *
          aux_singlyCancellativeCSRawB n k hk hkn F p) := by
  have hH := aux_integrable_singlyCancellativeCSFubiniIntegrand n k hk hkn
    rho hrho phi hphi F
  have houter := hH.integral_prod_left
  convert houter using 1
  funext p
  exact (aux_singlyCancellativeCSRawIntegral_apply n k hk hkn rho phi F p).symm
end Auto
