-- Prove2me | Theorems.hex_22.hex_b4.Thm_YangMillsZeroFree_mulUp_sound
-- name    : YangMillsZeroFree.mulUp_sound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:57:02.093782+00:00
-- url     : https://prove2.me/theorems/22b47f42-e0cf-5f7a-ba41-d01eb66031a0
-- title:
--   Mul Up sound: Mechanized soundness of `mulUp`: `a * b <= mulUp a b * S`
-- statement:
--   Mechanized soundness of `mulUp`: `a * b <= mulUp a b * S`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsZeroFree.mulUp_sound` from `src/lean/ZeroFreeCerts.lean` (`ARR-2026-6B99M5B5GM89WV1B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "One-Factorization Polymer Bounds and Sharp Complex Zero-Free Discs for d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-6B99M5B5GM89WV1B, https://airr.science/papers/ARR-2026-6B99M5B5GM89WV1B/ (DOI: 10.5281/zenodo.24646459) — src/lean/ZeroFreeCerts.lean#L35-L42

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem YangMillsZeroFree.mulUp_sound (a b : Nat) : a * b ≤ mulUp a b * S := by sorry
