-- Prove2me | solution 1 for Auto.aux_integralFct_fourier_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:06:17.369928+00:00
-- url     : https://prove2.me/submissions/4ed93b70-b2ea-4bd8-94e1-54d99fae351c

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_48.hex_dc.Thm_Auto_aux_realRescaled_fourier
public import Theorems.hex_ff.hex_6d.Thm_Auto_aux_fourier_tensor_two
public import Theorems.hex_a2.hex_85.Thm_Auto_aux_integralFctKernelAtScale_eq
public import Theorems.hex_80.hex_1e.Thm_Auto_aux_fourier_setIntegral_swap_of_integrable
public import Theorems.hex_79.hex_aa.Thm_Auto_aux_integralFct_fourier_zero_outside_band
public import Theorems.hex_1b.hex_fe.Thm_Auto_aux_integralFctKernelAtScale_triple_integrable
public import Theorems.hex_5b.hex_fb.Thm_Auto_aux_fourier_mul_const

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution
    (psi : SchwartzMap ℝ ℝ)
    (hpsi : Function.support (FourierTransform.fourier (fun x : ℝ ↦ (psi x : ℂ))) ⊆
      Set.Icc (-1 : ℝ) (-(1 / 4 : ℝ)) ∪ Set.Icc (1 / 4 : ℝ) 1)
    (ell : ℤ) :
    Function.support (FourierTransform.fourier
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (aux_integralFctKernelAtScale ((2 : ℝ) ^ ell) (fun x ↦ psi x) u : ℂ))) ⊆
      aux_productSet (aux_integralFctBand ell) := by
  intro xi hxi
  by_contra hx
  apply Function.mem_support.mp hxi
  let s : ℝ := (2 : ℝ) ^ ell
  have hs : 0 < s := zpow_pos (by norm_num) _
  let k : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun t u =>
    (aux_bf_realRescaled (s * t) (fun x => psi x) (u 0) *
      aux_bf_realRescaled (s * t) (fun x => psi x) (u 1) * t⁻¹ : ℂ)
  have hk : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => k q.1 q.2)
      ((volume.restrict (Set.Icc 1 2)).prod volume) := by
    simpa [s, k] using aux_integralFctKernelAtScale_triple_integrable psi s hs
  have hkernel :
      (fun u : EuclideanSpace ℝ (Fin 2) =>
        (aux_integralFctKernelAtScale s (fun x => psi x) u : ℂ)) =
        fun u => ∫ t : ℝ in Set.Icc 1 2, k t u := by
    funext u
    rw [aux_integralFctKernelAtScale_eq s hs.ne' _ u]
    simpa [k] using
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Icc (1 : ℝ) 2))
        (f := fun t : ℝ =>
          aux_bf_realRescaled (s * t) (fun x => psi x) (u 0) *
            aux_bf_realRescaled (s * t) (fun x => psi x) (u 1) * t⁻¹)).symm
  rw [show ((2 : ℝ) ^ ell) = s by rfl, hkernel]
  rw [aux_fourier_setIntegral_swap_of_integrable k 1 2 xi hk]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [aux_productSet, Set.mem_ofPred_eq] at hx
  rcases not_and_or.mp hx with hx0 | hx1
  · have hst : 0 < s * t := mul_pos hs (lt_of_lt_of_le zero_lt_one ht.1)
    have hk_t : k t = fun u =>
        (aux_bf_realRescaled (s * t) (fun x => psi x) (u 0) : ℂ) *
          (aux_bf_realRescaled (s * t) (fun x => psi x) (u 1) : ℂ) * (t⁻¹ : ℂ) := by
      funext u
      dsimp [k]
      push_cast
      ring
    rw [hk_t, aux_fourier_mul_const,
      aux_fourier_tensor_two, aux_realRescaled_fourier (s * t) hst,
      aux_realRescaled_fourier (s * t) hst]
    rw [aux_integralFct_fourier_zero_outside_band psi hpsi ell t ht (xi 0) hx0]
    simp
  · have hst : 0 < s * t := mul_pos hs (lt_of_lt_of_le zero_lt_one ht.1)
    have hk_t : k t = fun u =>
        (aux_bf_realRescaled (s * t) (fun x => psi x) (u 0) : ℂ) *
          (aux_bf_realRescaled (s * t) (fun x => psi x) (u 1) : ℂ) * (t⁻¹ : ℂ) := by
      funext u
      dsimp [k]
      push_cast
      ring
    rw [hk_t, aux_fourier_mul_const,
      aux_fourier_tensor_two, aux_realRescaled_fourier (s * t) hst,
      aux_realRescaled_fourier (s * t) hst]
    rw [aux_integralFct_fourier_zero_outside_band psi hpsi ell t ht (xi 1) hx1]
    simp
end Auto
