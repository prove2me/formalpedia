-- Prove2me | solution 1 for TreeCoverHarmonicSharp.harmonic_beats_grid_1_to_10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:06:24.193347+00:00
-- url     : https://prove2.me/submissions/97041f65-14ce-4db6-96fe-214e9f0a0d35

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution :
    dirichletD 1 = 1 ∧ dirichletD 2 = 3 ∧ dirichletD 3 = 5 ∧ dirichletD 4 = 8 ∧
    dirichletD 5 = 10 ∧ dirichletD 6 = 14 ∧ dirichletD 7 = 16 ∧ dirichletD 8 = 20 ∧
    dirichletD 9 = 23 ∧ dirichletD 10 = 27 ∧
    ((List.range 10).all fun t =>
      let L := t + 1
      decide (dirichletD L > (L / 2) * ((L + 1) / 2))) = true := by
  decide
