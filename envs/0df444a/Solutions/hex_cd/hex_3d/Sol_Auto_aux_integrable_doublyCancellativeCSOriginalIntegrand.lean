-- Prove2me | solution 1 for Auto.aux_integrable_doublyCancellativeCSOriginalIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:34.191217+00:00
-- url     : https://prove2.me/submissions/b232bb57-5ecb-41b6-8afc-3f857fece7eb

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_07.hex_d9.Thm_Auto_aux_integrable_doublyCancellativeCSExpandedIntegrand
public import Theorems.hex_64.hex_f0.Thm_Auto_aux_measurePreserving_doublyCancellativeCSGlobalToOriginal
public import Theorems.hex_21.hex_06.Thm_Auto_aux_doublyCancellativeCSOriginalIntegrand_comp_globalToOriginal
public import Theorems.hex_e7.hex_06.Thm_Auto_aux_measurable_doublyCancellativeCSOriginalIntegrand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (aux_doublyCancellativeCSOriginalIntegrand n k hk hkn rho phi F) := by
  have hglobal := aux_integrable_doublyCancellativeCSExpandedIntegrand n k hk hkn
    rho hrho phi hphi F
  have hcomp : Integrable
      (aux_doublyCancellativeCSOriginalIntegrand n k hk hkn rho phi F ∘
        aux_doublyCancellativeCSGlobalToOriginal n k hkn) := by
    rw [aux_doublyCancellativeCSOriginalIntegrand_comp_globalToOriginal]
    exact hglobal
  have hmeas : AEStronglyMeasurable
      (aux_doublyCancellativeCSOriginalIntegrand n k hk hkn rho phi F) volume :=
    (aux_measurable_doublyCancellativeCSOriginalIntegrand n k hk hkn rho hrho
      phi hphi F).aestronglyMeasurable
  exact ((aux_measurePreserving_doublyCancellativeCSGlobalToOriginal n k hkn).integrable_comp
    hmeas).mp hcomp
end Auto
