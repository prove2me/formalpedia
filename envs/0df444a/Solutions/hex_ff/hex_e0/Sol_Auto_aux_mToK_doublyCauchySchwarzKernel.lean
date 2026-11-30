-- Prove2me | solution 1 for Auto.aux_mToK_doublyCauchySchwarzKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:36:19.275177+00:00
-- url     : https://prove2.me/submissions/85cd4052-8ebb-4d14-b4a5-a3c71fb4aceb

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0
public import Theorems.hex_ab.hex_8c.Thm_Auto_aux_realConvolution_memW0
public import Theorems.hex_b2.hex_06.Thm_Auto_aux_mToK_cauchySchwarzKernel_eq_singlyCancellative
public import Theorems.hex_25.hex_c7.Thm_Auto_aux_realConvolution_to_doubleIntegral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k J : ℕ) (hk : 1 ≤ k) (rho : Fin J → MKernel k)
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j)) (i : Fin k) :
    mToK k hk (doublyCauchySchwarzKernel rho phi i) =
      doublyCancellativeKernel (k + 1) J (fun j => mToK k hk (rho j)) phi := by
  let psi : Fin J → ℝ → ℝ := fun j => realConvolution (phi j) (phi j)
  have hpsi (j : Fin J) : MemW0 (psi j) :=
    aux_realConvolution_memW0 (phi j) (phi j) (hphi j) (hphi j)
  have hK (j : Fin J) : MemW0 (mToK k hk (rho j)) :=
    mToK_memW0 k k hk le_rfl (rho j) (hrho j)
  calc
    mToK k hk (doublyCauchySchwarzKernel rho phi i) =
        mToK k hk (cauchySchwarzKernel rho psi i) := by rfl
    _ = singlyCancellativeKernel k J (fun j => mToK k hk (rho j)) psi :=
      aux_mToK_cauchySchwarzKernel_eq_singlyCancellative k J hk rho psi hrho hpsi i
    _ = doublyCancellativeKernel (k + 1) J (fun j => mToK k hk (rho j)) phi := by
      funext u
      unfold singlyCancellativeKernel doublyCancellativeKernel
      apply Finset.sum_congr rfl
      intro j _
      exact aux_realConvolution_to_doubleIntegral k (mToK k hk (rho j))
        (hK j) (phi j) (hphi j) u
end Auto
