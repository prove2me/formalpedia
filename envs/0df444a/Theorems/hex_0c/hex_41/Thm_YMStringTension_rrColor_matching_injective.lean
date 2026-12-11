-- Prove2me | Theorems.hex_0c.hex_41.Thm_YMStringTension_rrColor_matching_injective
-- name    : YMStringTension.rrColor_matching_injective
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:50:34.913871+00:00
-- url     : https://prove2.me/theorems/0c41964f-3760-5793-af92-9702748d3060
-- title:
--   Rr Color matching injective: Universal matching injectivity (no link-parity collision in any color class `c`):
-- statement:
--   Universal matching injectivity (no link-parity collision in any color class `c`):
--       if `a, b1, b2 < 2d - 1` have the same round-robin color with `a`, then `b1 = b2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMStringTension.rrColor_matching_injective` from `src/lean/StringTensionCerts.lean` (`ARR-2026-40EBAXYFYK903B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Plaquette Chromatic Number, Prefix-Free Surface Entropy, and Certified Volume-Uniform String-Tension Lower Bounds for d-Dimensional SU(N) Wilson Lattice Y", AIRR.SCIENCE record ARR-2026-40EBAXYFYK903B6R, https://airr.science/papers/ARR-2026-40EBAXYFYK903B6R/ (DOI: 10.5281/zenodo.24644536) — src/lean/StringTensionCerts.lean#L60-L71

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem YMStringTension.rrColor_matching_injective (d a b1 b2 : Nat) (hd : d >= 2)
    (ha : a < 2 * d - 1) (hb1 : b1 < 2 * d - 1) (hb2 : b2 < 2 * d - 1)
    (heq : (d * (a + b1)) % (2 * d - 1) = (d * (a + b2)) % (2 * d - 1)) :
    b1 = b2 := by sorry
