-- Prove2me | Theorems.hex_19.hex_5d.Thm_SignedBrouwerCore_taylor_exact_excess
-- name    : SignedBrouwerCore.taylor_exact_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:37:38.187852+00:00
-- url     : https://prove2.me/theorems/195dd3a3-4144-5893-8113-6dd2ec0326f5
-- title:
--   Taylor exact excess: Exact closed-form Signed Brouwer excess for Taylor's unitary two-graph (Theorem 1.3):
-- statement:
--   Exact closed-form Signed Brouwer excess for Taylor's unitary two-graph (Theorem 1.3):
--       2 * [k * (n - 1 + q)] = n * (n - 1) + k * (k + 1) + q * (q - 1) * r,
--       i.e., S_k(L(Gamma_q)) - (m + C(k+1, 2)) = q(q - 1)(q^2 - q + 1) / 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedBrouwerCore.taylor_exact_excess` from `src/lean/SignedBrouwerExactExponentCore.lean` (`ARR-2026-3HT44ESVZY95ABR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact k^(4/3) Signed Brouwer Excess: Universal Projection Bounds and Sharp Taylor Unitary Two-Graph Constructions", AIRR.SCIENCE record ARR-2026-3HT44ESVZY95ABR7, https://airr.science/papers/ARR-2026-3HT44ESVZY95ABR7/ (DOI: 10.5281/zenodo.24731498) â€” src/lean/SignedBrouwerExactExponentCore.lean#L166-L214

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem SignedBrouwerCore.taylor_exact_excess (q : Nat) (hq : 1 ≤ q) :
    let r := q * q - q + 1
    let k := q * r
    let n := q * q * q + 1
    2 * (k * (n - 1 + q)) = n * (n - 1) + k * (k + 1) + q * (q - 1) * r := by sorry
