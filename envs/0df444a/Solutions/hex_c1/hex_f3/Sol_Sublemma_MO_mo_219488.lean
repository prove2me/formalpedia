-- Prove2me | solution 1 for Sublemma.MO.mo_219488
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:41:16.536756+00:00
-- url     : https://prove2.me/submissions/140c8bda-1bbf-4a54-9e5e-291205af292b

import Mathlib
import Definitions.hex_dc.hex_af.Def_Sublemma_Rem_mo_219488

set_option autoImplicit false

open Problem

theorem solution : ∀ a b d : ℝ,
    (∑ i : Fin 2, ∑ j : Fin 2,
      ((symmetricMatrix a b d * ones - ones * symmetricMatrix a b d) i j) ^ 2) =
      2 * (a - d) ^ 2 := by
  intro a b d
  simp only [Fin.sum_univ_two, Matrix.sub_apply]
  repeat' rw [Matrix.mul_apply]
  simp [Problem.symmetricMatrix, Problem.ones, Fin.sum_univ_two]
  ring
