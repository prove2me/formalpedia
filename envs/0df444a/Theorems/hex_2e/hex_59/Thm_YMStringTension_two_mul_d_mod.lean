-- Prove2me | Theorems.hex_2e.hex_59.Thm_YMStringTension_two_mul_d_mod
-- name    : YMStringTension.two_mul_d_mod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:46:47.653945+00:00
-- url     : https://prove2.me/theorems/2e59e233-31a7-5826-918c-052af52773e8
-- title:
--   Two mul d mod: Key modular identity: for every `d >= 2`, `2 * d ≡ 1 (mod 2d - 1)`
-- statement:
--   Key modular identity: for every `d >= 2`, `2 * d ≡ 1 (mod 2d - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMStringTension.two_mul_d_mod` from `src/lean/StringTensionCerts.lean` (`ARR-2026-40EBAXYFYK903B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Plaquette Chromatic Number, Prefix-Free Surface Entropy, and Certified Volume-Uniform String-Tension Lower Bounds for d-Dimensional SU(N) Wilson Lattice Y", AIRR.SCIENCE record ARR-2026-40EBAXYFYK903B6R, https://airr.science/papers/ARR-2026-40EBAXYFYK903B6R/ (DOI: 10.5281/zenodo.24644536) — src/lean/StringTensionCerts.lean#L27-L33

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem YMStringTension.two_mul_d_mod (d : Nat) (hd : d >= 2) : (2 * d) % (2 * d - 1) = 1 := by sorry
