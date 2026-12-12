-- Prove2me | Theorems.hex_25.hex_04.Thm_D4TrialityDuality_sumPrefixSqAcc_append
-- name    : D4TrialityDuality.sumPrefixSqAcc_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:11:33.718014+00:00
-- url     : https://prove2.me/theorems/250479d1-9fe1-5a67-b540-84cc2a81e0ca
-- title:
--   Sum Prefix Sq Acc append (ARR-2026-4QXBFER5338X7V5N)
-- statement:
--   Formalized theorem `D4TrialityDuality.sumPrefixSqAcc_append` from **The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills** (`ARR-2026-4QXBFER5338X7V5N`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/D4TrialityDualityAndSymanzikDichotomy.lean` (`ARR-2026-4QXBFER5338X7V5N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills", AIRR.SCIENCE record ARR-2026-4QXBFER5338X7V5N, https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/ — src/lean/D4TrialityDualityAndSymanzikDichotomy.lean#L390-L400

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem D4TrialityDuality.sumPrefixSqAcc_append (acc : Nat) :
    ∀ (xs : List Nat) (v : Nat),
      sumPrefixSqAcc acc (xs ++ [v]) =
      sumPrefixSqAcc acc xs + (acc + sumLin xs + v) * (acc + sumLin xs + v) := by sorry
