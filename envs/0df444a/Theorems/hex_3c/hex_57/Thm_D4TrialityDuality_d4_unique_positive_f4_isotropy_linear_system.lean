-- Prove2me | Theorems.hex_3c.hex_57.Thm_D4TrialityDuality_d4_unique_positive_f4_isotropy_linear_system
-- name    : D4TrialityDuality.d4_unique_positive_f4_isotropy_linear_system
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:11:07.730168+00:00
-- url     : https://prove2.me/theorems/3c572113-ff66-575e-9d83-d61314db6831
-- title:
--   D4 unique positive f4 isotropy linear system: Theorem 5 (Unique Solution of the W(B4)-Basis Constant-Field `F^4` O(4)-Invariance System):
-- statement:
--   Theorem 5 (Unique Solution of the W(B4)-Basis Constant-Field `F^4` O(4)-Invariance System):
--       In the 4-dimensional W(B4)-invariant parity-even quartic basis
--       `(S4, S22_comp, S22_adj, Pf_cross)` (scaled by 24 to integers), the linear
--       system enforcing `O(4)`-invariance of `Q4_tri + (wf/24)*Q4_fol + (wc/24)*Q4_cross`
--       has the unique solution `wf = 1, wc = 1` (i.e. `w_fol = w_cross = 1/24`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `D4TrialityDuality.d4_unique_positive_f4_isotropy_linear_system` from `src/lean/D4TrialityDualityAndSymanzikDichotomy.lean` (`ARR-2026-4QXBFER5338X7V5N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills", AIRR.SCIENCE record ARR-2026-4QXBFER5338X7V5N, https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/ — src/lean/D4TrialityDualityAndSymanzikDichotomy.lean#L256-L269

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem D4TrialityDuality.d4_unique_positive_f4_isotropy_linear_system (wf wc : Int) :
    ((9 + 3 * wc = 2 * (3 + 2 * wf + wc) ∧
      6 * wc - 2 * (3 + 2 * wf + wc) = -6 * wc) ↔
     (wf = 1 ∧ wc = 1)) := by sorry
