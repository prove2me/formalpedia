-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.advice_decision_nonmembership_iff_superpolynomial_errors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:50:02.96825+00:00
-- url     : https://prove2.me/submissions/6585db8c-35a2-4c5d-98a3-3c62d49a345e

import Theorems.hex_d6.hex_1d.Thm_StudentTeacher976_Adaptivity_advised_selector_nonexistence_iff_superpolynomial_failures
import Theorems.hex_00.hex_fc.Thm_StudentTeacher976_Adaptivity_advice_decision_iff_advised_boolean_function

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) :
    L∉DeltaPoly i ↔
      ∀ f : Word → Word, AdviceComputations.InFPAdvice i f →
        ∀ (p : Polynomial ℕ) (N : ℕ), ∃ (n : ℕ) (V : Finset Word),
          0<n ∧ N≤n ∧
          (∀ x∈V,x.length=n ∧ ¬(x∈L ↔ (f x).headD false=true)) ∧
          p.eval n<V.card  := by
  classical
  let R : SearchRelation := fun x y => x∈L ↔ y.headD false=true
  have htotal (x : Word) : ∃ y,R x y ∧ y.length≤(1 : Polynomial ℕ).eval x.length := by
    by_cases hx : x∈L
    · exact ⟨[true],by simp [R,hx],by simp⟩
    · exact ⟨[false],by simp [R,hx],by simp⟩
  have hc := advised_selector_nonexistence_iff_superpolynomial_failures i R 1 htotal
  constructor
  · intro hL
    apply hc.mp
    intro hselector
    exact hL ((advice_decision_iff_advised_boolean_function i L).mpr hselector)
  · intro hmany hL
    exact (hc.mpr hmany) ((advice_decision_iff_advised_boolean_function i L).mp hL)
end
