-- Prove2me | solution 1 for Auto.aux_integralFctKernel_fourier_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:46:34.384812+00:00
-- url     : https://prove2.me/submissions/62ec4aad-47f2-41e6-99fe-35a0ede06afb

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_48.hex_dc.Thm_Auto_aux_realRescaled_fourier
public import Theorems.hex_ff.hex_6d.Thm_Auto_aux_fourier_tensor_two
public import Theorems.hex_80.hex_1e.Thm_Auto_aux_fourier_setIntegral_swap_of_integrable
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
theorem _root_.solution (psi : SchwartzMap ℝ ℝ) :
    FourierTransform.fourier
      (fun u : EuclideanSpace ℝ (Fin 2) =>
        (integralFctKernel (fun x => psi x) u : ℂ)) =
      aux_integralFctFourierKernel psi := by
  let k : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun t u =>
    (aux_bf_realRescaled t (fun x => psi x) (u 0) *
      aux_bf_realRescaled t (fun x => psi x) (u 1) * t⁻¹ : ℂ)
  have hk : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => k q.1 q.2)
      ((volume.restrict (Icc (1 : ℝ) 2)).prod volume) := by
    simpa [k] using aux_integralFctKernelAtScale_triple_integrable psi 1 (by norm_num)
  have hkernel :
      (fun u : EuclideanSpace ℝ (Fin 2) =>
        (integralFctKernel (fun x => psi x) u : ℂ)) =
        fun u => ∫ t : ℝ in Icc (1 : ℝ) 2, k t u := by
    funext u
    change (↑(∫ t : ℝ in Icc (1 : ℝ) 2,
      aux_bf_realRescaled t (fun x => psi x) (u 0) *
        aux_bf_realRescaled t (fun x => psi x) (u 1) * t⁻¹) : ℂ) = _
    simpa [k] using
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Icc (1 : ℝ) 2))
        (f := fun t : ℝ =>
          aux_bf_realRescaled t (fun x => psi x) (u 0) *
            aux_bf_realRescaled t (fun x => psi x) (u 1) * t⁻¹)).symm
  funext xi
  rw [hkernel, aux_fourier_setIntegral_swap_of_integrable k 1 2 xi hk]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have hkt : k t = fun u =>
      (aux_bf_realRescaled t (fun x => psi x) (u 0) : ℂ) *
        (aux_bf_realRescaled t (fun x => psi x) (u 1) : ℂ) * (t⁻¹ : ℂ) := by
    funext u
    dsimp [k]
    push_cast
    ring
  rw [hkt, aux_fourier_mul_const, aux_fourier_tensor_two,
    aux_realRescaled_fourier t htpos, aux_realRescaled_fourier t htpos]
  rw [Complex.ofReal_inv]
end Auto
