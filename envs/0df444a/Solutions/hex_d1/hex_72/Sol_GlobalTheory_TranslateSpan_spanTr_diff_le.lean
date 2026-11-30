-- Prove2me | solution 1 for GlobalTheory.TranslateSpan.spanTr_diff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:53.927384+00:00
-- url     : https://prove2.me/submissions/ac954415-7e9f-4b14-9a4a-587eeaf18a85

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TranslateSpan
variable {G : Type} [CommGroup G] (L : G → ℝ) {ι : Type} [Fintype ι] (χ : ι → G →* ℂˣ)
namespace GlobalTheory.TranslateSpan
theorem _root_.solution (hL : ∀ x y, L (x * y) = L x + L y) (P : ι → ℂ[X]) (s : G) (a : ℂ) :
    spanTr L χ (fun i => diff (χ i s : ℂˣ) a (L s) (P i)) ≤ spanTr L χ P := by
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun s' => ?_)
  have h1 : (fun t : G => ∑ i, (P i).eval ((L ((s * s') * t) : ℝ) : ℂ) *
      ((χ i ((s * s') * t) : ℂˣ) : ℂ)) ∈ spanTr L χ P := Submodule.subset_span ⟨s * s', rfl⟩
  have h2 : (fun t : G => ∑ i, (P i).eval ((L (s' * t) : ℝ) : ℂ) *
      ((χ i (s' * t) : ℂˣ) : ℂ)) ∈ spanTr L χ P := Submodule.subset_span ⟨s', rfl⟩
  have h3 := Submodule.sub_mem _ h1 (Submodule.smul_mem _ a h2)
  rw [SetLike.mem_coe]
  convert h3 using 1
  funext t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc s s' t, hL s (s' * t), map_mul (χ i) s]
  simp only [diff, eval_sub, eval_mul, eval_C, taylor_eval, Units.val_mul, Complex.ofReal_add]
  rw [add_comm ((L s : ℝ) : ℂ)]
  ring
end GlobalTheory.TranslateSpan
