-- Prove2me | Theorems.hex_1b.hex_23.Thm_D4TrialityDuality_sumLin_reverse_eq
-- name    : D4TrialityDuality.sumLin_reverse_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:11:39.621083+00:00
-- url     : https://prove2.me/theorems/1b23e78f-6e06-5224-af66-20d4b2a394ba
-- title:
--   Sum Lin reverse eq (ARR-2026-4QXBFER5338X7V5N)
-- statement:
--   Formalized theorem `D4TrialityDuality.sumLin_reverse_eq` from **The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills** (`ARR-2026-4QXBFER5338X7V5N`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/D4TrialityDualityAndSymanzikDichotomy.lean` (`ARR-2026-4QXBFER5338X7V5N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills", AIRR.SCIENCE record ARR-2026-4QXBFER5338X7V5N, https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/ — src/lean/D4TrialityDualityAndSymanzikDichotomy.lean#L402-L412

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem D4TrialityDuality.sumLin_reverse_eq : ∀ xs : List Nat, sumLin xs.reverse = sumLin xs := by sorry
