-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_3_3_cost_profit_translation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:30:32.759817+00:00
-- url     : https://prove2.me/submissions/80a7c809-35be-4a34-8695-442dfa1f2ab2

import Mathlib

theorem solution (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) (hy : y ∈ stdSimplex ℝ (Fin n)) :
    let Ah : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => 1 - A k l
    let Bh : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => 1 - B k l
    ((∀ k l, A k l ∈ Set.Icc (0 : ℝ) 1) → ∀ k l, Ah k l ∈ Set.Icc (0 : ℝ) 1) ∧
    ((∀ k l, B k l ∈ Set.Icc (0 : ℝ) 1) → ∀ k l, Bh k l ∈ Set.Icc (0 : ℝ) 1) ∧
    (((∀ x' ∈ stdSimplex ℝ (Fin n), x' ⬝ᵥ A.mulVec y ≤ x ⬝ᵥ A.mulVec y) ∧
      (∀ y' ∈ stdSimplex ℝ (Fin n), x ⬝ᵥ B.mulVec y' ≤ x ⬝ᵥ B.mulVec y)) ↔
     ((∀ x' ∈ stdSimplex ℝ (Fin n), x ⬝ᵥ Ah.mulVec y ≤ x' ⬝ᵥ Ah.mulVec y) ∧
      (∀ y' ∈ stdSimplex ℝ (Fin n), x ⬝ᵥ Bh.mulVec y ≤ x ⬝ᵥ Bh.mulVec y'))) := by
  intro Ah Bh
  have key : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ), u ∈ stdSimplex ℝ (Fin n) →
      v ∈ stdSimplex ℝ (Fin n) →
      u ⬝ᵥ (Matrix.of fun k l => 1 - M k l).mulVec v = 1 - u ⬝ᵥ M.mulVec v := by
    intro M u v hu hv
    have h1 : (Matrix.of fun k l => 1 - M k l).mulVec v = fun k => 1 - M.mulVec v k := by
      funext k
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, one_mul,
        Finset.sum_sub_distrib, hv.2]
    rw [h1]
    simp only [dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib, hu.2]
  refine ⟨?_, ?_, ?_⟩
  · intro h k l
    obtain ⟨h0, h1⟩ := h k l
    simp only [Ah, Matrix.of_apply, Set.mem_Icc]
    constructor <;> linarith
  · intro h k l
    obtain ⟨h0, h1⟩ := h k l
    simp only [Bh, Matrix.of_apply, Set.mem_Icc]
    constructor <;> linarith
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
      · rw [key A x y hx hy, key A x' y hx' hy]; linarith [h1 x' hx']
      · rw [key B x y hx hy, key B x y' hx hy']; linarith [h2 y' hy']
    · rintro ⟨h1, h2⟩
      refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
      · have := h1 x' hx'
        rw [key A x y hx hy, key A x' y hx' hy] at this; linarith
      · have := h2 y' hy'
        rw [key B x y hx hy, key B x y' hx hy'] at this; linarith
