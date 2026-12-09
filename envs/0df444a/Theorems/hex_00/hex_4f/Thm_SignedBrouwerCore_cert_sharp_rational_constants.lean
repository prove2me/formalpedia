-- Prove2me | Theorems.hex_00.hex_4f.Thm_SignedBrouwerCore_cert_sharp_rational_constants
-- name    : SignedBrouwerCore.cert_sharp_rational_constants
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:36:44.204214+00:00
-- url     : https://prove2.me/theorems/004f84b9-f2a0-50b0-8a9c-ec77fe72e01f
-- title:
--   Cert sharp rational constants: Zero-axiom rfl certificates for universal non-asymptotic and Nagura constants:
-- statement:
--   Zero-axiom rfl certificates for universal non-asymptotic and Nagura constants:
--       (1) Universal non-asymptotic constant < 8: 3^3 * 7^4 < 128 * 8^3 (64827 < 65536).
--       (2) Sharp signed-complete constant > 59/100 and < 3/5:
--           (59/100)^3 < 27/128 < (3/5)^3.
--       (3) Sharp asymptotic universal constant < 7/4: 27 * 25 / 128 < (7/4)^3.
--       (4) Nagura [x, 6x/5] lower constant: 6/5 - (6/5)^4 / 2 = 102/625 > 4/25.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedBrouwerCore.cert_sharp_rational_constants` from `src/lean/SignedBrouwerExactExponentCore.lean` (`ARR-2026-3HT44ESVZY95ABR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact k^(4/3) Signed Brouwer Excess: Universal Projection Bounds and Sharp Taylor Unitary Two-Graph Constructions", AIRR.SCIENCE record ARR-2026-3HT44ESVZY95ABR7, https://airr.science/papers/ARR-2026-3HT44ESVZY95ABR7/ (DOI: 10.5281/zenodo.24731498) â€” src/lean/SignedBrouwerExactExponentCore.lean#L231-L244

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem SignedBrouwerCore.cert_sharp_rational_constants :
    (3 ^ 3 * 7 ^ 4 < 128 * 8 ^ 3) ∧
    (59 ^ 3 * 128 < 27 * 100 ^ 3) ∧
    (27 * 5 ^ 3 < 128 * 3 ^ 3) ∧
    (27 * 25 * 4 ^ 3 < 128 * 7 ^ 3) ∧
    (2 * 6 * 5 ^ 3 - 6 ^ 4 = 204 ∧ 204 * 25 > 4 * 1250) ∧
    (2 * 156 ^ 3 < 4 * 125 ^ 3) := by sorry
