-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.ApproximationGraph.approxGraph_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T16:40:23.141912+00:00
-- url     : https://prove2.me/submissions/f3a56227-9caf-4ff6-b368-dd326cf97de1

import Definitions.hex_ca.hex_77.Def_ReciprocityTheory_SemistableReduction_ApproxGraphB
import Definitions.hex_56.hex_15.Def_ReciprocityTheory_SemistableReduction_ApproxGraphC
import Theorems.hex_63.hex_0f.Thm_ReciprocityTheory_MultiplicativeHeights_ApproximationGraph_pos_small_of_orth
import Theorems.hex_8f.hex_24.Thm_ReciprocityTheory_MultiplicativeHeights_ApproximationGraph_euc_eq_zero
import Theorems.hex_1d.hex_43.Thm_ReciprocityTheory_MultiplicativeHeights_ApproximationGraph_jForm_self
import Theorems.hex_e4.hex_17.Thm_ReciprocityTheory_MultiplicativeHeights_ApproximationGraph_negSq_eq
import Theorems.hex_ec.hex_a8.Thm_ReciprocityTheory_MultiplicativeHeights_ApproximationGraph_posPart_add_negPart
import Theorems.hex_f6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_ApproximationGraph_posSq_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.ApproximationGraph
open ComplexConjugate
namespace ReciprocityTheory.MultiplicativeHeights.ApproximationGraph
theorem _root_.solution {r p : ℕ} {μ ρ : ℝ} (X : Fin r → Fin r → ℂ) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1)
    (hX : ∀ j : Fin r, (j : ℕ) < p →
      normSq (X j - (approxR r μ ρ : ℂ) • (Pi.single j 1 : Fin r → ℂ)) ≤ μ ^ 2)
    (y : Fin r → ℂ) (hy : ∀ j : Fin r, (j : ℕ) < p → jForm p (X j) y = 0) (hy0 : y ≠ 0) :
    (jForm p y y).re < 0 := by
  have hs := pos_small_of_orth X hμ hρ hρ1 hX y hy
  rw [jForm_self, Complex.ofReal_re, posSq_eq, negSq_eq]
  have hA := norm_nonneg (euc (posPart p y))
  have hB := norm_nonneg (euc (negPart p y))
  have hB0 : 0 < ‖euc (negPart p y)‖ := by
    refine lt_of_le_of_ne hB fun h => hy0 ?_
    have hA0 : ‖euc (posPart p y)‖ = 0 :=
      le_antisymm (by rw [← h, mul_zero] at hs; exact hs) hA
    rw [← posPart_add_negPart p y, euc_eq_zero (norm_eq_zero.mp hA0),
      euc_eq_zero (norm_eq_zero.mp h.symm), add_zero]
  have hk : ρ / 3 ≤ 1 / 3 := by linarith
  have hs' : ‖euc (posPart p y)‖ ≤ ‖euc (negPart p y)‖ / 3 :=
    hs.trans (by nlinarith)
  nlinarith [mul_le_mul hs' hs' hA (by linarith : (0 : ℝ) ≤ ‖euc (negPart p y)‖ / 3)]
end ReciprocityTheory.MultiplicativeHeights.ApproximationGraph
