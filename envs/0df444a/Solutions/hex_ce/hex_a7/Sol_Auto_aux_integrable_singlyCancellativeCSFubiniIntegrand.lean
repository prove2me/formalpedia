-- Prove2me | solution 1 for Auto.aux_integrable_singlyCancellativeCSFubiniIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:03:05.9744+00:00
-- url     : https://prove2.me/submissions/11cbccc5-4c03-4edf-8bb8-5a69c55133dd

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_0a.hex_cb.Thm_Auto_aux_integrable_singlyCancellativeOriginalIntegrand
public import Theorems.hex_68.hex_be.Thm_Auto_aux_measurePreserving_singlyCancellativeBaseChangeGeneral
public import Theorems.hex_73.hex_ac.Thm_Auto_aux_singlyCancellativeOriginalIntegrand_comp_baseChangeGeneral
public import Theorems.hex_1b.hex_34.Thm_Auto_aux_measurePreserving_singlyCancellativeCSFubiniReorder
public import Theorems.hex_b4.hex_9e.Thm_Auto_aux_singlyCancellativeCSFubiniIntegrand_comp_reorder

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (aux_singlyCancellativeCSFubiniIntegrand n k hk hkn rho phi F) := by
  have hbase : Integrable
      (aux_singlyCancellativeBaseIntegrand n k hk hkn rho phi F) := by
    have horig := aux_integrable_singlyCancellativeOriginalIntegrand n k hk hkn
      rho hrho phi hphi F
    have hmp := aux_measurePreserving_singlyCancellativeBaseChangeGeneral n k
    have hcomp := hmp.integrable_comp_of_integrable horig
    rw [aux_singlyCancellativeOriginalIntegrand_comp_baseChangeGeneral] at hcomp
    exact hcomp
  have hcomp : Integrable (aux_singlyCancellativeCSFubiniIntegrand n k hk hkn rho phi F ∘
      aux_singlyCancellativeCSFubiniReorder n k) := by
    rw [aux_singlyCancellativeCSFubiniIntegrand_comp_reorder]
    exact hbase
  have hinv := (aux_measurePreserving_singlyCancellativeCSFubiniReorder n k).symm
    (aux_singlyCancellativeCSFubiniReorder n k)
  have htarget := hinv.integrable_comp_of_integrable hcomp
  simpa [Function.comp_def] using htarget
end Auto
