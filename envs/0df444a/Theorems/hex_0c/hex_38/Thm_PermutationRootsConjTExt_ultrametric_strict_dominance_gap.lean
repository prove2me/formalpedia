-- Prove2me | Theorems.hex_0c.hex_38.Thm_PermutationRootsConjTExt_ultrametric_strict_dominance_gap
-- name    : PermutationRootsConjTExt.ultrametric_strict_dominance_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:11:05.625161+00:00
-- url     : https://prove2.me/theorems/0c38ddfe-bde2-5209-8501-fa951587ed08
-- title:
--   Ultrametric strict dominance gap: Theorem 4: Ultrametric strict dominance step for phi(n) = (v + 1) * n + f(n)
-- statement:
--   Theorem 4: Ultrametric strict dominance step for phi(n) = (v + 1) * n + f(n)
--       where f is monotone (representing v_p(n!)) with step f(M) = f(M - 1) + dM.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutationRootsConjTExt.ultrametric_strict_dominance_gap` from `lean/PermutationRootsConjTExt.lean` (`ARR-2026-2P7XZS5ZK68S4RP1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Unconditional Resolution of Rivera Conjecture 1.4, General-Remainder Artin-Hasse p-adic Valuation Laws, Sharp Parity Splits, Complete {2,3,5,7}-Smooth ", AIRR.SCIENCE record ARR-2026-2P7XZS5ZK68S4RP1, https://airr.science/papers/ARR-2026-2P7XZS5ZK68S4RP1/ — lean/PermutationRootsConjTExt.lean#L87-L97

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem PermutationRootsConjTExt.ultrametric_strict_dominance_gap
    (v M j fM fPrev fj dM : Nat)
    (hstep : fM = fPrev + dM)
    (hmono : fj ≤ fPrev)
    (hj : j + 1 ≤ M) :
    (v + 1) * M + fM ≥ ((v + 1) * j + fj) + (v + 1) + dM := by sorry
