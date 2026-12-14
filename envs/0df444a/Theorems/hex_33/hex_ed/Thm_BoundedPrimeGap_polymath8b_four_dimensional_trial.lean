-- Prove2me | Theorems.hex_33.hex_ed.Thm_BoundedPrimeGap_polymath8b_four_dimensional_trial
-- name    : BoundedPrimeGap.polymath8b_four_dimensional_trial
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T17:37:01.328709+00:00
-- url     : https://prove2.me/theorems/33edd07c-07df-586b-8ebc-e5b91841d61b
-- title:
--   A four-dimensional affine sieve trial with ratio strictly above 2.00558
-- statement:
--   There is a real square-integrable function supported on the nonnegative four-dimensional simplex of radius 1.168, with positive square integral, for which the sum of the four squared one-coordinate marginal integrals on the three-dimensional simplex of radius 0.832, divided by the square integral, strictly exceeds 2.00558. Each half-line integral is squared before integration over the three remaining coordinates.
-- source:
--   D. H. J. Polymath, arXiv:1407.4897v4, Theorem 3.13(xii′), §7.3, equation (128), https://arxiv.org/html/1407.4897v4#S7.SS3 . The proof gives a corrected rational coefficient for the strict bound.

import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2

open MeasureTheory Set BoundedPrimeGap

theorem BoundedPrimeGap.polymath8b_four_dimensional_trial :
    ∃ F : (Fin 4 → ℝ) → ℝ,
      MemLp F 2 volume ∧
      (∀ t, t ∉ simplex (1 + 0.168) 4 → F t = 0) ∧
      0 < integralI F ∧
      (2.00558 : ℝ) <
        (∑ i : Fin 4, ∫ y in simplex (1 - 0.168) 3,
          (∫ s in Ici (0 : ℝ), F (i.insertNth (α := fun _ => ℝ) s y)) ^ 2) / integralI F := by
  sorry
