-- Prove2me | solution 1 for Auto.aux_singlyCancellative_normalizedCubeBL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:53:34.265119+00:00
-- url     : https://prove2.me/submissions/2adfdb89-3e9c-463f-9880-bea8b5d6b129

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_2e.hex_ad.Thm_Auto_cubeBLInequality
public import Theorems.hex_1b.hex_84.Thm_Auto_aux_memW0_schwartzMap
public import Theorems.hex_4a.hex_00.Thm_Auto_aux_memW0_singlyCancellativeSliceKernel
public import Theorems.hex_ee.hex_d6.Thm_Auto_aux_eLpNorm_one_toReal_singlyCancellativeSliceKernel_le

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
    (hkn : k < n) (rho : KKernel k) (hrho : MemW0 rho)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    |cubeBrascampLiebForm n k hk hkn.le (aux_singlyCancellativeSliceKernel k rho)
      (F ⟨k - 1, by omega⟩)| ≤
      (eLpNorm rho 1 volume).toReal := by
  let i0 : Fin n := ⟨k - 1, by omega⟩
  have hExp : k - 1 + min (n - (k - 1)) 2 = k + min (n - k) 1 := by
    omega
  have hFnorm : eLpNorm (F i0)
      ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) volume = 1 := by
    simpa [i0, hExp] using hF i0
  have hcube := cubeBLInequality n k hk hkn.le
    (aux_singlyCancellativeSliceKernel k rho)
    (aux_memW0_singlyCancellativeSliceKernel k rho hrho) (F i0)
    (aux_memW0_schwartzMap n (F i0)) hFnorm
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  have hLtop : eLpNorm (aux_singlyCancellativeSliceKernel k rho) 1 volume ≠ ∞ := by
    exact (memLp_one_iff_integrable.mpr
      (aux_memW0_integrable_of_addHaar
        (aux_memW0_singlyCancellativeSliceKernel k rho hrho))).eLpNorm_ne_top
  have hreal : ‖cubeBrascampLiebForm n k hk hkn.le
      (aux_singlyCancellativeSliceKernel k rho) (F i0)‖ ≤
      (eLpNorm (aux_singlyCancellativeSliceKernel k rho) 1 volume).toReal := by
    simpa using ENNReal.toReal_mono hLtop hcube
  simpa only [Real.norm_eq_abs] using
    hreal.trans (aux_eLpNorm_one_toReal_singlyCancellativeSliceKernel_le k rho hrho)
end Auto
