-- Prove2me | solution 1 for QMomentMatch.FirstBound.Supplement.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T22:54:45.265523+00:00
-- url     : https://prove2.me/submissions/9ebbe1ed-15d1-4b8b-9a2e-4be29a84307f

import Mathlib
import Theorems.hex_5a.hex_16.Thm_QMomentMatch_FirstBound_Supplement_lemma_3_5_lebesgue_bound

open Polynomial


theorem part1 (d : ℕ) (s : Fin (d + 1) → ℕ) (hs : StrictMono s) :
    ∀ P : ℝ[X], P.natDegree ≤ d → ∀ x : ℝ,
      P.eval x = ∑ i, P.eval (s i : ℝ) *
        ∏ h ∈ Finset.univ.erase i, (x - (s h : ℝ)) / ((s i : ℝ) - (s h : ℝ)) := by
  intro P hP x
  have hinj : Function.Injective (fun i : Fin (d+1) => (s i : ℝ)) := by
    intro a b hab
    exact hs.injective (by simpa using hab)
  have hinj' : Set.InjOn (fun i : Fin (d+1) => (s i : ℝ)) (Finset.univ : Finset (Fin (d+1))) := hinj.injOn
  have hdeg : P.degree < (Finset.univ : Finset (Fin (d+1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hP)
  have := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (d+1)))) (v := fun i => (s i : ℝ)) (f := P) hinj' hdeg
  conv_lhs => rw [this]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, Lagrange.basis]
  congr 1
  rw [eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor, div_eq_inv_mul, mul_comm]

theorem solution (A d : ℕ) (hA : 2 ≤ A) (hd : d ≤ A) (s : Fin (d + 1) → ℕ)
    (hs : StrictMono s) (hsA : ∀ i, s i ≤ A) :
    (∀ P : ℝ[X], P.natDegree ≤ d → ∀ x : ℝ,
      P.eval x = ∑ i, P.eval (s i : ℝ) *
        ∏ h ∈ Finset.univ.erase i, (x - (s h : ℝ)) / ((s i : ℝ) - (s h : ℝ))) ∧
    (∀ t : ℕ, t ≤ A →
      ∑ i, |∏ h ∈ Finset.univ.erase i, ((t : ℝ) - (s h : ℝ)) / ((s i : ℝ) - (s h : ℝ))| ≤
        (4 : ℝ) ^ (A - 1)) :=
  ⟨part1 d s hs, QMomentMatch.FirstBound.Supplement.lemma_3_5_lebesgue_bound A d hA hd s hs hsA⟩
