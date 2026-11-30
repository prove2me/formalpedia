-- Prove2me | solution 1 for AnalyticReference.An.norm_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:30:59.038398+00:00
-- url     : https://prove2.me/submissions/11546c1a-a9b7-4ca0-8fd0-5bf2d019c331

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Theorems.hex_68.hex_10.Thm_AnalyticReference_An_exists_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open Matrix
open scoped ComplexOrder MatrixOrder
variable {r k : ℕ}
namespace AnalyticReference.An
theorem _root_.solution {Γ : Matrix (Fin r) (Fin r) ℂ} {K : ℝ} (hΓ : Γ.PosSemidef)
    (h : ((K : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - Γ).PosSemidef) (p q : Fin r) : ‖Γ p q‖ ≤ K := by
  obtain ⟨S, hS⟩ := exists_factor hΓ
  have hd : ∀ p, ∑ i, ‖S i p‖ ^ 2 ≤ K := fun p => by
    have h1 := (Complex.nonneg_iff.1 (h.diag_nonneg (i := p))).1
    have h2 : (Γ p p).re = ∑ i, ‖S i p‖ ^ 2 := by
      rw [hS, mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp [h2] at h1
    exact h1
  have h3 : ‖Γ p q‖ ≤ ∑ i, (‖S i p‖ ^ 2 + ‖S i q‖ ^ 2) / 2 := by
    rw [hS, mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [conjTranspose_apply, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖S i p‖ - ‖S i q‖)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h3
  linarith [hd p, hd q]
end AnalyticReference.An
