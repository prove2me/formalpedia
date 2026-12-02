-- Prove2me | solution 1 for PolynomialPackingMM.IntegerRecursion.linearity_inputs
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:05:04.820484+00:00
-- url     : https://prove2.me/submissions/cd35bafe-9a0b-4de3-aafc-883b12b36564

import Definitions.hex_0d.hex_7e.Def_PolynomialPackingMM_IntegerRecursion_PackingOperations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open PolynomialPackingMM.IntegerRecursion
open scoped BigOperators

private theorem a179_sum_separatelyLinear {α β γ : Type}
    (s : Finset α) (t : Finset β) (c : γ → α → β → Laurent) :
    SeparatelyLinear (fun (A : α → Laurent) (B : β → Laurent) (o : γ) =>
      ∑ a ∈ s, ∑ b ∈ t, c o a b * A a * B b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    funext o
    simp [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · intro r x y
    funext o
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring
  · intro x y z
    funext o
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro r x y
    funext o
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring

private theorem a179_sub_separatelyLinear {U V W : Type}
    [AddCommGroup U] [Module Laurent U] [AddCommGroup V] [Module Laurent V]
    [AddCommGroup W] [Module Laurent W] (f g : U → V → W)
    (hf : SeparatelyLinear f) (hg : SeparatelyLinear g) :
    SeparatelyLinear (fun x y => f x y - g x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    dsimp only
    rw [hf.1, hg.1]
    abel
  · intro r x y
    dsimp only
    rw [hf.2.1, hg.2.1, smul_sub]
  · intro x y z
    dsimp only
    rw [hf.2.2.1, hg.2.2.1]
    abel
  · intro r x y
    dsimp only
    rw [hf.2.2.2, hg.2.2.2, smul_sub]

theorem solution :
  (∀ (mode : Mode) (T S : Tasks) (D : PackingData T S), D.Valid mode →
    SeparatelyLinear D.evaluate ∧ SeparatelyLinear D.error) ∧
  (∀ (mode : Mode) (T S : Tasks) (D : SLPackingData T S), D.Valid mode →
    SeparatelyLinear D.output ∧ SeparatelyLinear D.error) := by
  constructor
  · intro mode T S D hD
    have he : SeparatelyLinear D.evaluate :=
      a179_sum_separatelyLinear Finset.univ Finset.univ D.coefficient
    refine ⟨he, ?_⟩
    exact a179_sub_separatelyLinear _ _ he
      (a179_sum_separatelyLinear Finset.univ Finset.univ
        (fun o a b => rationalLaurent (targetCoefficient T o a b)))
  · intro mode T S D hD
    have he : SeparatelyLinear D.output :=
      a179_sum_separatelyLinear (commonLeftKeys T) Finset.univ D.coefficient
    refine ⟨he, ?_⟩
    exact a179_sub_separatelyLinear _ _ he
      (a179_sum_separatelyLinear (commonLeftKeys T) Finset.univ
        (fun o a b => rationalLaurent (sameLeftTarget T o a b)))
