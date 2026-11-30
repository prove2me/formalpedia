-- Prove2me | solution 1 for Auto.integralFct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:05:32.95688+00:00
-- url     : https://prove2.me/submissions/479a2121-fe26-4c88-8837-3854c72f3ecd

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_98.hex_3a.Thm_Auto_aux_band_subset_annulus
public import Theorems.hex_ce.hex_1a.Thm_Auto_aux_integralFctKernelAtScale_nonnegative
public import Theorems.hex_d6.hex_77.Thm_Auto_aux_integralFct_fourier_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ)
    (hpsi : Function.support
      (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
        Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1)
    (ell : ℤ) :
    (∀ u : EuclideanSpace ℝ (Fin 2),
      aux_integralFctKernelAtScale ((2 : ℝ) ^ ell) (fun x ↦ psi x) u =
        aux_integralFctKernelAtScale ((2 : ℝ) ^ ell) (fun x ↦ psi x)
          (aux_swapTwo u)) ∧
    (∀ f : ℝ → ℝ, aux_bounded f →
      0 ≤ ∫ u : EuclideanSpace ℝ (Fin 2),
        f (u 0) * f (u 1) *
          aux_integralFctKernelAtScale ((2 : ℝ) ^ ell) (fun x ↦ psi x) u) ∧
    (Function.support (FourierTransform.fourier
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (aux_integralFctKernelAtScale ((2 : ℝ) ^ ell) (fun x ↦ psi x) u : ℂ))) ⊆
        aux_productSet (aux_integralFctBand ell) ∧
      aux_productSet (aux_integralFctBand ell) ⊆
        aux_productSet (aux_annulusOne ((2 : ℝ) ^ (-ell)) ((2 : ℝ) ^ 3))) := by
  have hs : 0 < (2 : ℝ) ^ ell := zpow_pos (by norm_num) _
  refine ⟨?_, ?_, ?_⟩
  · intro u
    unfold aux_integralFctKernelAtScale rescaled integralFctKernel aux_swapTwo
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_eq_mul_right_iff, inv_eq_zero]
    exact Or.inl (mul_comm _ _)
  · intro f hf
    exact aux_integralFctKernelAtScale_nonnegative psi ((2 : ℝ) ^ ell) hs f hf
  · refine ⟨aux_integralFct_fourier_support psi hpsi ell, ?_⟩
    intro xi hxi
    rcases hxi with ⟨hx0, hx1⟩
    let r : ℝ := (2 : ℝ) ^ (-ell)
    have hr : 0 ≤ r := (zpow_pos (by norm_num) _).le
    have hpow3 : (2 : ℝ) ^ (-3 - ell) = r / 8 := by
      dsimp [r]
      rw [show (-3 - ell : ℤ) = (-3 : ℤ) + (-ell) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg]
      norm_num
      ring
    have hR : ((2 : ℝ) ^ 3) = 8 := by norm_num
    have hband : aux_integralFctBand ell ⊆
        aux_annulusOne ((2 : ℝ) ^ (-ell)) ((2 : ℝ) ^ 3) := by
      rw [show aux_integralFctBand ell = Set.Icc (-r) (-(r / 8)) ∪ Set.Icc (r / 8) r by
            dsimp [aux_integralFctBand, r]
            rw [hpow3],
          show aux_annulusOne ((2 : ℝ) ^ (-ell)) ((2 : ℝ) ^ 3) =
            {x : ℝ | r / 8 ≤ |x| ∧ |x| ≤ 8 * r} by
            dsimp [aux_annulusOne, r]
            rw [hR]]
      exact aux_band_subset_annulus r hr
    exact ⟨hband hx0, hband hx1⟩
end Auto
