-- Prove2me | solution 1 for Auto.aux_doublyCancellativeCSRawFubiniIntegrand_comp_reorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:43:35.422228+00:00
-- url     : https://prove2.me/submissions/54c36e2d-6b96-47d1-b124-88003ca07774

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_1a.hex_24.Thm_Auto_aux_singlyCancellative_product_split
public import Theorems.hex_6b.hex_81.Thm_Auto_aux_doublyCancellativeCSRawFubiniReorder_apply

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
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    aux_doublyCancellativeCSRawFubiniIntegrand k rho phi F ∘
      aux_doublyCancellativeCSRawFubiniReorder k =
      aux_doublyCancellativeCSRawBaseIntegrand k rho phi F := by
  funext p
  rcases p with ⟨⟨y, t, r, x⟩, q⟩
  change aux_doublyCancellativeCSRawFubiniIntegrand k rho phi F
    (aux_doublyCancellativeCSRawFubiniReorder k ((y, (t, (r, x))), q)) = _
  rw [aux_doublyCancellativeCSRawFubiniReorder_apply]
  unfold aux_doublyCancellativeCSRawFubiniIntegrand
    aux_doublyCancellativeCSRawBaseIntegrand
  rw [aux_singlyCancellative_product_split (k + 1 + 1) (k + 1)
    (by omega) (by omega) F y r x]
  ring
end Auto
