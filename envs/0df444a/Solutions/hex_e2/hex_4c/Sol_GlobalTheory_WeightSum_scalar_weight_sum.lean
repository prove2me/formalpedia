-- Prove2me | solution 1 for GlobalTheory.WeightSum.scalar_weight_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:06:29.197662+00:00
-- url     : https://prove2.me/submissions/1f85d4dc-bf4d-4b51-ba87-80eaf1a56c6f

import Mathlib
import Definitions.hex_e8.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalarWeightSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.WeightSum
namespace GlobalTheory.WeightSum
theorem _root_.solution {ι : Type} (S : Finset ι) (w : ι → ℤ) (a : ι → ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∑ s ∈ S, z ^ w s * a s = 0) :
    ∑ s ∈ S, (w s : ℂ) * a s = 0 := by
  have hG : HasDerivAt (fun u : ℂ => ∑ s ∈ S, Complex.exp ((w s : ℂ) * (u * Complex.I)) * a s)
      (∑ s ∈ S, ((w s : ℂ) * Complex.I) * a s) ((0 : ℝ) : ℂ) := by
    apply HasDerivAt.fun_sum
    intro s _
    have h1 : HasDerivAt (fun u : ℂ => (w s : ℂ) * (u * Complex.I)) ((w s : ℂ) * Complex.I)
        ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const Complex.I).const_mul (w s : ℂ)
    have h2 := h1.cexp.mul_const (a s)
    simpa using h2
  have hg := hG.comp_ofReal
  have hz : (fun t : ℝ => ∑ s ∈ S, Complex.exp ((w s : ℂ) * ((t : ℂ) * Complex.I)) * a s)
      = fun _ => (0 : ℂ) := by
    funext t
    have := h (Complex.exp (t * Complex.I)) (Complex.norm_exp_ofReal_mul_I t)
    simpa only [← Complex.exp_int_mul] using this
  rw [hz] at hg
  have h0 := hg.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have h3 : (∑ s ∈ S, (w s : ℂ) * a s) * Complex.I = 0 := by
    rw [← h0, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  exact (mul_eq_zero.mp h3).resolve_right Complex.I_ne_zero
end GlobalTheory.WeightSum
