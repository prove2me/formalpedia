-- Prove2me | solution 1 for AsymTradingProphets.theorem_1_3_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:43:22.479054+00:00
-- url     : https://prove2.me/submissions/5d395b2e-8fb4-4b4d-885e-3e52fc0a778e

import Mathlib
import Definitions.hex_5b.hex_45.Def_AsymTradingProphets_Model
import Theorems.hex_ac.hex_fe.Thm_AsymTradingProphets_third_competitive
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphetsAux

open AsymTradingProphets

/-- skipping every request never changes the profit -/
lemma foldl_skip {T : ℕ} (B : ℕ) (l : List PriceTuple) (s : RunState) :
    (l.foldl (step B (openLoop (fun _ : Fin T => Action.skip))) s).profit = s.profit := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons, ih]
    simp [step, applyAction, openLoop]

/-- the expected offline optimum is nonnegative (skip everything) -/
lemma expectedOPT_nonneg (I : Instance) : 0 ≤ I.expectedOPT := by
  unfold Instance.expectedOPT
  refine integral_nonneg (fun x => ?_)
  have := Finset.le_sup' (I.offlineProfit x) (Finset.mem_univ (fun _ => Action.skip))
  refine le_trans (le_of_eq ?_) this
  simp only [Instance.offlineProfit, runFrom]
  rw [foldl_skip]; rfl

end AsymTradingProphetsAux

open AsymTradingProphets in
theorem solution (I : Instance) (hB : I.B = 1) (hB0 : I.B0 = 1)
    (hiid : ∀ t t' : Fin I.T, I.D t = I.D t')
    (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1) :
    ∃ A : OnlineAlgorithm, A.IntegrableFrom I I.B0 ∧
      (1 / 4 : ℝ) * I.expectedOPT ≤ A.expectedProfit I := by
  obtain ⟨A, hA, h⟩ := AsymTradingProphets.third_competitive I hB hB0 hOPT hb
  refine ⟨A, hA, le_trans ?_ h⟩
  have h0 := AsymTradingProphetsAux.expectedOPT_nonneg I
  nlinarith
