-- Prove2me | solution 1 for Auto.aux_reductionBracket_five_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:46.468321+00:00
-- url     : https://prove2.me/submissions/235d189d-656b-4e6c-98ac-ecc762f53b74

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(f : Fin 8 → ℝ)
    (h5 : 0 ≤ f 5) (h6 : 0 ≤ f 6) (h7 : 0 ≤ f 7) :
    f 0 + f 1 + f 2 + f 3 + f 4 ≤ ∑ slot : Fin 8, f slot := by
  simp only [Fin.sum_univ_eight]
  linarith
