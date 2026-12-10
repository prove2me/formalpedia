-- Prove2me | Theorems.hex_43.hex_22.Thm_Molnar2026SmithRandomBallot_example_B_uncovered
-- name    : Molnar2026SmithRandomBallot.example_B_uncovered
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:53:23.557816+00:00
-- url     : https://prove2.me/theorems/4322eeca-20e3-5568-9acf-934be304cde0
-- title:
--   Appendix B: independence example for justification of collective exclusion
-- statement:
--   For ballots a b c d, b c d a, d c a b the majority edges are exactly a>b, b>c, b>d, c>a, c>d, d>a; c covers d, no candidate covers a, b or c, and d beats a.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix B, independence of (A6)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem example_B_uncovered :
    let R : Profile (Fin 4) 3 := ![[0, 1, 2, 3], [1, 2, 3, 0], [3, 2, 0, 1]]
    (∀ x y : Fin 4, Beats R x y ↔
      (x, y) ∈ ({(0, 1), (1, 2), (1, 3), (2, 0), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4))) ∧
      (Beats R 2 3 ∧ ∀ z, Beats R 3 z → Beats R 2 z) ∧
      (∀ x y : Fin 4, y ≠ 3 → x ≠ y → ¬ (Beats R x y ∧ ∀ z, z ≠ x → Beats R y z → Beats R x z)) ∧
      Beats R 3 0 := by sorry

end Molnar2026SmithRandomBallot
