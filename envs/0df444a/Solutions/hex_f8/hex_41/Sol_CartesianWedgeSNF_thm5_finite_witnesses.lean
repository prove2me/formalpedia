-- Prove2me | solution 1 for CartesianWedgeSNF.thm5_finite_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:23:33.998233+00:00
-- url     : https://prove2.me/submissions/c53a0bde-0475-4922-be9c-42495ee1816e

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem solution :
    gramProdAux 12 [3, 4] = 432 ∧
    gramProdAux 15 [3, 5] = 2025 ∧
    gramProdAux 8 [2, 2, 2] = 64 ∧
    gramProdAux 18 [2, 3, 3] = 11664 ∧
    gramProdAux 27 [3, 3, 3] = 531441 ∧
    gramProdAux 12 [3, 4] * 17 = 7344 ∧
    gramProdAux 15 [3, 5] * 28 = 56700 ∧
    gramProdAux 8 [2, 2, 2] * 12 = 768 ∧
    gramProdAux 27 [3, 3, 3] * 54 = 28697814 ∧
    (3 * 2 ^ (3 * 3 - 1) = 768) ∧
    (4 * 2 ^ (4 * 4 - 1) = 131072) := by
  decide
