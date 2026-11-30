-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_13_two_occurrence_closures
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:24:15.565822+00:00
-- url     : https://prove2.me/submissions/9925573f-ac27-4626-a576-57a398a24916

import Mathlib

set_option autoImplicit false

theorem solution (H : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    ((∀ a b c d : Fin 2, a.val + b.val + c.val + d.val ≠ 2 → H a b c d = 0) →
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
          H a b c d * (!![(1 : ℂ), 0; 0, 1] a b * !![(1 : ℂ), 0; 0, 1] c d) =
        (1 / 2 : ℂ) * (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            H a b c d * (!![(0 : ℂ), 1; 1, 0] a c * !![(0 : ℂ), 1; 1, 0] b d)) +
        (1 / 2 : ℂ) * (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            H a b c d * (!![(0 : ℂ), 1; 1, 0] a d * !![(0 : ℂ), 1; 1, 0] b c)) -
        (1 / 2 : ℂ) * (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            H a b c d * (!![(0 : ℂ), 1; 1, 0] a b * !![(0 : ℂ), 1; 1, 0] c d))) ∧
    (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
          H a b c d * (!![(0 : ℂ), 1; -1, 0] a b * !![(0 : ℂ), 1; -1, 0] c d) =
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            H a b c d * (!![(0 : ℂ), 1; 1, 0] a d * !![(0 : ℂ), 1; 1, 0] b c)) -
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
            H a b c d * (!![(0 : ℂ), 1; 1, 0] a c * !![(0 : ℂ), 1; 1, 0] b d))) := by
  constructor
  · intro hEO
    simp only [Fin.sum_univ_two]
    have h1 := hEO 0 0 0 0 (by decide)
    have h2 := hEO 0 0 0 1 (by decide)
    have h3 := hEO 0 0 1 0 (by decide)
    have h4 := hEO 0 1 0 0 (by decide)
    have h5 := hEO 1 0 0 0 (by decide)
    have h6 := hEO 1 1 1 0 (by decide)
    have h7 := hEO 1 1 0 1 (by decide)
    have h8 := hEO 1 0 1 1 (by decide)
    have h9 := hEO 0 1 1 1 (by decide)
    have h10 := hEO 1 1 1 1 (by decide)
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    ring
  · simp only [Fin.sum_univ_two]
    simp
    ring
