-- Prove2me | solution 1 for sudoku16_xor_weight55_residual_pair_presentation_number
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:29:31.024937+00:00
-- url     : https://prove2.me/submissions/a4e851f1-1655-453e-8b55-044c6b62bc3b

import Definitions.hex_06.hex_5b.Def_sudoku16_xor_weight55_minimum_residual_pair_presentation
import Theorems.hex_5f.hex_ea.Thm_sudoku16_xor_weight55_thirty_three_pairs_suffice
import Theorems.hex_09.hex_08.Thm_sudoku16_xor_weight55_every_residual_pair_presentation_needs_33

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option Elab.async false
theorem solution : ResidualPairMinimum.selected.card = 33 ∧ ResidualPairMinimum.Presents ResidualPairMinimum.selected ∧ (∀ s : Finset (Fin 91), ResidualPairMinimum.Presents s → 33 ≤ s.card) :=
  ⟨by decide +kernel, sudoku16_xor_weight55_thirty_three_pairs_suffice, sudoku16_xor_weight55_every_residual_pair_presentation_needs_33⟩
