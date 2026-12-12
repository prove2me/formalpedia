-- Prove2me | Theorems.hex_05.hex_08.Thm_D4TrialityDuality_sumPrefixSq_eq_rev
-- name    : D4TrialityDuality.sumPrefixSq_eq_rev
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:12:08.420857+00:00
-- url     : https://prove2.me/theorems/05088453-3d90-508f-ac8a-1590e472f437
-- title:
--   Sum Prefix Sq eq rev (ARR-2026-4QXBFER5338X7V5N)
-- statement:
--   Formalized theorem `D4TrialityDuality.sumPrefixSq_eq_rev` from **The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills** (`ARR-2026-4QXBFER5338X7V5N`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/D4TrialityDualityAndSymanzikDichotomy.lean` (`ARR-2026-4QXBFER5338X7V5N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills", AIRR.SCIENCE record ARR-2026-4QXBFER5338X7V5N, https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/ — src/lean/D4TrialityDualityAndSymanzikDichotomy.lean#L426-L437

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem D4TrialityDuality.sumPrefixSq_eq_rev : ∀ rs : List Nat, sumPrefixSq rs.reverse = sumPrefixSqRev rs := by sorry
