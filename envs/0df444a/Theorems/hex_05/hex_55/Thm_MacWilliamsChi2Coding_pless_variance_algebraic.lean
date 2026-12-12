-- Prove2me | Theorems.hex_05.hex_55.Thm_MacWilliamsChi2Coding_pless_variance_algebraic
-- name    : MacWilliamsChi2Coding.pless_variance_algebraic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:30:25.014866+00:00
-- url     : https://prove2.me/theorems/0555e5d6-725b-5c08-af66-c4eea189df7f
-- title:
--   Pless variance algebraic: Exact Pless variance algebraic identity (cleared by q^2):
-- statement:
--   Exact Pless variance algebraic identity (cleared by q^2):
--       q^2*E2 - (q*E1)^2 = n*(q-1) + 2*A2p + (q-2)*A1p - A1p^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.pless_variance_algebraic` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L736-L779

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.pless_variance_algebraic (n q A1p A2p qE1 q2E2 : Int)
    (h1 : qE1 = n * (q - 1) - A1p)
    (h2 : 2 * A2p = q2E2 + (q - 2 - 2 * n * (q - 1)) * qE1 + n * (n - 1) * ((q - 1) * (q - 1))) :
    q2E2 - qE1 * qE1 = n * (q - 1) + 2 * A2p + (q - 2) * A1p - A1p * A1p := by sorry
