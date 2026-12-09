-- Prove2me | solution 1 for MinkowskiQuantumTE.thm6_minkowski_gram_obstruction_signatures
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:27:40.068384+00:00
-- url     : https://prove2.me/submissions/9f84321b-5e64-4412-90a5-c6f7234791ee

import Definitions.hex_d6.hex_37.Def_MinkowskiQuantumTangElphickCore_8X3BT0

open MinkowskiQuantumTE MinkowskiQuantumTE.ZQ MinkowskiQuantumTE.ZG

theorem solution :
    checkGramNegEigenspace 3 = true ∧
    checkGramNegEigenspace 4 = true ∧
    checkGramNegEigenspace 6 = true ∧
    (3 - 1 > 1 ∧ 4 - 1 > 2 ∧ 6 - 1 > 4) :=
  ⟨rfl, rfl, rfl, by decide⟩
