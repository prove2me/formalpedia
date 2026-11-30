-- Prove2me | solution 1 for Auto.singlyCancellativeKernel_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:19:59.381681+00:00
-- url     : https://prove2.me/submissions/3b5ec287-f7a6-431c-a100-103c716787dd

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_f7.hex_3f.Thm_Auto_aux_memW0_singlyCancellativeSummand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k J : ℕ) (_hJ : 1 ≤ J) (_hk : 1 ≤ k)
    (_hkn : k < n) (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    MemW0 (singlyCancellativeKernel k J rho phi) := by
  unfold singlyCancellativeKernel
  apply aux_memW0_finset_sum Finset.univ
  intro j _
  exact aux_memW0_singlyCancellativeSummand k (rho j) (hrho j) (phi j) (hphi j)
end Auto
