-- Prove2me | solution 1 for BalancedKneser.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:47:01.526112+00:00
-- url     : https://prove2.me/submissions/fe44af40-d09a-4e69-8a28-a75a179bd297

import Mathlib
import Definitions.hex_1e.hex_94.Def_BalancedKneser_KG
import Definitions.hex_62.hex_66.Def_BalancedKneser_pentagonLabelSets

/-!
Informal proof. Suppose the label colours `c i = φ(A i)` are distinct; then `c` is a bijection
of `Fin 5`, and `ψ = c⁻¹ ∘ φ` satisfies the same ball condition with `ψ(A i) = i`.
Write `e j = {j, j+1}` for the five pentagon edges and `v j = ψ(e j)`.
* `Z = e j` meets every label except `A (j+3)`, so its missing colour is `j+3`; the edges
  `e (j-1), e j, e (j+1)` meet `Z`, so none of them has colour `j+3`.
* `Z = A j` meets the labels `A j, A (j+2), A (j+3)` and every edge except `e (j+2)`, so some
  colour outside `{j, j+2, j+3}` is avoided by those four edges.
A kernel check over the `5^5` edge colourings `v` shows the two conditions are incompatible.
-/

open BalancedKneser

def p33Edge (j : Fin 5) : KSet 5 2 := ⟨{j, j + 1}, by revert j; decide⟩

def p33Lab (i : Fin 5) : KSet 5 2 := ⟨pentA i, pentA_card i⟩

lemma p33_meet_lab_edge : ∀ i j : Fin 5, i ≠ j + 3 → (pentA i ∩ {j, j + 1}).Nonempty := by
  unfold pentA; decide

lemma p33_meet_edge_edge : ∀ k j : Fin 5, (k = j + 4 ∨ k = j ∨ k = j + 1) →
    (({k, k + 1} : Finset (Fin 5)) ∩ {j, j + 1}).Nonempty := by
  decide

lemma p33_meet_lab_lab : ∀ i j : Fin 5, (i = j ∨ i = j + 2 ∨ i = j + 3) →
    (pentA i ∩ pentA j).Nonempty := by
  unfold pentA; decide

lemma p33_meet_edge_lab : ∀ k j : Fin 5, k ≠ j + 2 →
    (({k, k + 1} : Finset (Fin 5)) ∩ pentA j).Nonempty := by
  unfold pentA; decide

lemma p33_core : ∀ a b c d e : Fin 5,
    (∀ j k : Fin 5, (k = j + 4 ∨ k = j ∨ k = j + 1) → ![a, b, c, d, e] k ≠ j + 3) →
    (∀ j : Fin 5, ∃ col : Fin 5, (∀ i : Fin 5, (i = j ∨ i = j + 2 ∨ i = j + 3) → i ≠ col) ∧
      (∀ k : Fin 5, k ≠ j + 2 → ![a, b, c, d, e] k ≠ col)) → False := by
  decide +kernel

theorem solution (φ : KSet 5 2 → Fin 5)
    (hball : ∀ Z : KSet 5 2, ∃ col : Fin 5, ∀ A : KSet 5 2, (A.1 ∩ Z.1).Nonempty → φ A ≠ col) :
    ¬ Function.Injective (fun i : Fin 5 => φ ⟨pentA i, pentA_card i⟩) := by
  intro hinj
  let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let ψ : KSet 5 2 → Fin 5 := fun A => σ.symm (φ A)
  have hψlab : ∀ i, ψ (p33Lab i) = i := fun i => σ.symm_apply_apply i
  have hψ : ∀ Z : KSet 5 2, ∃ col, ∀ A : KSet 5 2, (A.1 ∩ Z.1).Nonempty → ψ A ≠ col := by
    intro Z
    obtain ⟨col, h⟩ := hball Z
    exact ⟨σ.symm col, fun A hA heq => h A hA (σ.symm.injective heq)⟩
  let v : Fin 5 → Fin 5 := fun k => ψ (p33Edge k)
  have hA : ∀ j k : Fin 5, (k = j + 4 ∨ k = j ∨ k = j + 1) → v k ≠ j + 3 := by
    intro j k hk
    obtain ⟨col, h⟩ := hψ (p33Edge j)
    have hcol : col = j + 3 := by
      by_contra hne
      exact h (p33Lab col) (p33_meet_lab_edge col j hne) (hψlab col)
    rw [← hcol]
    exact h (p33Edge k) (p33_meet_edge_edge k j hk)
  have hB : ∀ j : Fin 5, ∃ col : Fin 5, (∀ i : Fin 5, (i = j ∨ i = j + 2 ∨ i = j + 3) → i ≠ col) ∧
      (∀ k : Fin 5, k ≠ j + 2 → v k ≠ col) := by
    intro j
    obtain ⟨col, h⟩ := hψ (p33Lab j)
    refine ⟨col, fun i hi => ?_, fun k hk => h (p33Edge k) (p33_meet_edge_lab k j hk)⟩
    have := h (p33Lab i) (p33_meet_lab_lab i j hi)
    rwa [hψlab] at this
  have hv : v = ![v 0, v 1, v 2, v 3, v 4] := by
    ext k; fin_cases k <;> rfl
  rw [hv] at hA hB
  exact p33_core _ _ _ _ _ hA hB
