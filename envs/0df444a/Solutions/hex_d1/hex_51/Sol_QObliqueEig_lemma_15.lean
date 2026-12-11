-- Prove2me | solution 1 for QObliqueEig.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:11:32.43798+00:00
-- url     : https://prove2.me/submissions/cd4368d8-c471-46fb-87d9-b57665f26663

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

theorem lemma_15_proved :
    (∀ z : ℂ, z ≠ -1 →
      ‖halfPlaneMap z‖ = ((z.re - 1) ^ 2 + z.im ^ 2) / ((z.re + 1) ^ 2 + z.im ^ 2) ∧
      ‖halfPlaneMap z‖ = 1 - 4 * z.re / ((z.re + 1) ^ 2 + z.im ^ 2)) ∧
    (∀ z : ℂ, z ≠ -1 →
      (0 < z.re → ‖halfPlaneMap z‖ < 1) ∧ (z.re = 0 → ‖halfPlaneMap z‖ = 1) ∧
      (z.re < 0 → 1 < ‖halfPlaneMap z‖)) ∧
    (∀ (z : ℂ) (δ : ℝ), ‖z‖ ≤ 1 / 2 → 0 ≤ δ →
      (δ ≤ z.re → ‖halfPlaneMap z‖ ≤ 1 - 16 / 9 * δ) ∧
      (z.re ≤ -δ → 1 + 16 / 9 * δ ≤ ‖halfPlaneMap z‖)) := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    intro w
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, sq]
  have hdenpos : ∀ z : ℂ, z ≠ -1 → 0 < (z.re + 1) ^ 2 + z.im ^ 2 := by
    intro z hz
    have hne : (z.re + 1) ^ 2 + z.im ^ 2 ≠ 0 := by
      intro hsum
      have h1 : z.re + 1 = 0 := by
        have hge : (0:ℝ) ≤ (z.re+1)^2 := sq_nonneg _
        have hge2 : (0:ℝ) ≤ z.im^2 := sq_nonneg _
        have h11 : (z.re+1)^2 = 0 := by linarith
        exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h11
      have h2 : z.im = 0 := by
        have hge : (0:ℝ) ≤ (z.re+1)^2 := sq_nonneg _
        have hge2 : (0:ℝ) ≤ z.im^2 := sq_nonneg _
        have h22 : z.im^2 = 0 := by linarith
        exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp h22
      apply hz
      apply Complex.ext <;> simp [h1, h2] <;> linarith
    exact lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hne)
  have key : ∀ z : ℂ, z ≠ -1 →
      ‖halfPlaneMap z‖ = ((z.re - 1) ^ 2 + z.im ^ 2) / ((z.re + 1) ^ 2 + z.im ^ 2) := by
    intro z _hz
    have e1 : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
      rw [hsq]; simp
    have e2 : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
      rw [hsq]; simp
    rw [halfPlaneMap, norm_div, norm_pow, norm_pow, e1, e2]
  have key2 : ∀ z : ℂ, z ≠ -1 →
      ‖halfPlaneMap z‖ = 1 - 4 * z.re / ((z.re + 1) ^ 2 + z.im ^ 2) := by
    intro z hz
    rw [key z hz]
    have hB : ((z.re + 1) ^ 2 + z.im ^ 2) ≠ 0 := ne_of_gt (hdenpos z hz)
    field_simp
    ring
  refine ⟨fun z hz => ⟨key z hz, key2 z hz⟩, ?_, ?_⟩
  · intro z hz
    have hB := hdenpos z hz
    rw [key2 z hz]
    refine ⟨?_, ?_, ?_⟩
    · intro hx
      have : 0 < 4 * z.re / ((z.re + 1) ^ 2 + z.im ^ 2) :=
        div_pos (by linarith) hB
      linarith
    · intro hx; rw [hx]; simp
    · intro hx
      have : 4 * z.re / ((z.re + 1) ^ 2 + z.im ^ 2) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hB
      linarith
  · intro z δ hz hδ
    have hz1 : z ≠ -1 := by
      intro h; subst h; norm_num at hz
    have hB := hdenpos z hz1
    rw [key2 z hz1]
    have hsqz : z.re ^ 2 + z.im ^ 2 ≤ 1 / 4 := by
      have h := hsq z
      have hle : ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) hz 2
      rw [h] at hle
      norm_num at hle ⊢; linarith
    have hxabs : |z.re| ≤ 1 / 2 := le_trans (Complex.abs_re_le_norm z) hz
    have hB_le : (z.re + 1) ^ 2 + z.im ^ 2 ≤ 9 / 4 := by
      have hx2 : z.re ≤ 1 / 2 := le_trans (le_abs_self z.re) hxabs
      nlinarith [hsqz, hx2]
    constructor
    · intro hx
      have hx0 : 0 ≤ 4 * z.re := by linarith
      have hdiv : 4 * z.re / (9 / 4 : ℝ) ≤
          4 * z.re / ((z.re + 1) ^ 2 + z.im ^ 2) :=
        div_le_div_of_nonneg_left hx0 hB hB_le
      have h169 : 16 / 9 * δ ≤ 4 * z.re / (9 / 4 : ℝ) := by
        have : (16 / 9 : ℝ) * δ ≤ 16 / 9 * z.re := by linarith [hx]
        have heq : (4 * z.re) / (9 / 4 : ℝ) = 16 / 9 * z.re := by ring
        rw [heq]; linarith
      linarith
    · intro hx
      have hx0 : 0 ≤ 4 * (-z.re) := by linarith
      have hdiv : 4 * (-z.re) / (9 / 4 : ℝ) ≤
          4 * (-z.re) / ((z.re + 1) ^ 2 + z.im ^ 2) :=
        div_le_div_of_nonneg_left hx0 hB hB_le
      have h169 : 16 / 9 * δ ≤ 4 * (-z.re) / (9 / 4 : ℝ) := by
        have h1 : (16 / 9 : ℝ) * δ ≤ 16 / 9 * (-z.re) := by linarith [hx]
        have heq : (4 * (-z.re)) / (9 / 4 : ℝ) = 16 / 9 * (-z.re) := by ring
        rw [heq]; linarith
      have hneg : 4 * z.re / ((z.re + 1) ^ 2 + z.im ^ 2)
          = -(4 * (-z.re) / ((z.re + 1) ^ 2 + z.im ^ 2)) := by ring
      rw [hneg]; linarith

end QObliqueEig

theorem solution :
    (∀ z : ℂ, z ≠ -1 →
      ‖QObliqueEig.halfPlaneMap z‖ = ((z.re - 1) ^ 2 + z.im ^ 2) / ((z.re + 1) ^ 2 + z.im ^ 2) ∧
      ‖QObliqueEig.halfPlaneMap z‖ = 1 - 4 * z.re / ((z.re + 1) ^ 2 + z.im ^ 2)) ∧
    (∀ z : ℂ, z ≠ -1 →
      (0 < z.re → ‖QObliqueEig.halfPlaneMap z‖ < 1) ∧ (z.re = 0 → ‖QObliqueEig.halfPlaneMap z‖ = 1) ∧
      (z.re < 0 → 1 < ‖QObliqueEig.halfPlaneMap z‖)) ∧
    (∀ (z : ℂ) (δ : ℝ), ‖z‖ ≤ 1 / 2 → 0 ≤ δ →
      (δ ≤ z.re → ‖QObliqueEig.halfPlaneMap z‖ ≤ 1 - 16 / 9 * δ) ∧
      (z.re ≤ -δ → 1 + 16 / 9 * δ ≤ ‖QObliqueEig.halfPlaneMap z‖)) :=
  QObliqueEig.lemma_15_proved

#print axioms solution
