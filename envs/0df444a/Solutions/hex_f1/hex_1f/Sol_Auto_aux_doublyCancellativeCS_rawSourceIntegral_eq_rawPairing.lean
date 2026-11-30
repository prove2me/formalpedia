-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCS_rawSourceIntegral_eq_rawPairing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:50.554015+00:00
-- url     : https://prove2.me/submissions/45b11e3f-56a5-4de5-8691-1009ab50c36d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_71.hex_ca.Thm_Auto_aux_measurePreserving_doublyCancellativeRawPairingShear
public import Theorems.hex_a5.hex_fd.Thm_Auto_aux_doublyCancellativeCSRawTargetIntegral_apply
public import Theorems.hex_b7.hex_b1.Thm_Auto_aux_doublyCancellativeCSRawTargetIntegrand_comp_shear
public import Theorems.hex_b5.hex_5d.Thm_Auto_aux_integrable_doublyCancellativeCSRawTargetIntegrand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ)
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ)
    (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    (∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ,
      aux_doublyCancellativeCSRawSourceIntegrand k rho phi F p) =
      ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p *
          aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
            phi F p * aux_doublyCancellativeCSRawB k phi F p := by
  let H := aux_doublyCancellativeCSRawTargetIntegrand k rho phi F
  have hH : Integrable H := by
    dsimp [H]
    exact aux_integrable_doublyCancellativeCSRawTargetIntegrand k rho hrho phi hphi F
  calc
    (∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ,
      aux_doublyCancellativeCSRawSourceIntegrand k rho phi F p) =
        ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ,
          H (aux_doublyCancellativeRawPairingShear k p) := by
            apply integral_congr_ae
            filter_upwards [] with p
            simpa [H, Function.comp_def] using
              (congrFun (aux_doublyCancellativeCSRawTargetIntegrand_comp_shear k rho phi F) p).symm
    _ = ∫ q : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ, H q :=
      (aux_measurePreserving_doublyCancellativeRawPairingShear k).integral_comp' H
    _ = ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        ∫ s : ℝ, H (p, s) := by
          simpa only [Measure.volume_eq_prod] using (integral_prod H hH)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with p
      exact aux_doublyCancellativeCSRawTargetIntegral_apply k rho phi F p
end Auto
