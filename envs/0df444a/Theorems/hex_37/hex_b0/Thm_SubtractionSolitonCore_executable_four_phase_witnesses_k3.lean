-- Prove2me | Theorems.hex_37.hex_b0.Thm_SubtractionSolitonCore_executable_four_phase_witnesses_k3
-- name    : SubtractionSolitonCore.executable_four_phase_witnesses_k3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:52:24.236909+00:00
-- url     : https://prove2.me/theorems/37b0258b-35c1-5994-a421-0e6cd70fe210
-- title:
--   Executable four phase witnesses k3: Theorem 14 (Kernel-Certified Four-Phase Witnesses for `k = 3`, `b = 6`, `d = 5`):
-- statement:
--   Theorem 14 (Kernel-Certified Four-Phase Witnesses for `k = 3`, `b = 6`, `d = 5`):
--       Directly proves, via `validSg3Prefix_sound` and fast O(N) certificate checking (`decide`),
--       exact witnesses across all four phases of `S(3, m)` for the mathematical function `sg3`:
--       - Phase I (`m = 3, c = 14`): exact 14-window period `p = 5` from `q_G = 38`, last G-mismatch at `37` (`3 ≠ 1`), last P-mismatch at `36` (`2` vs `0`);
--       - Phase II (`m = 4, c = 19`): pure periodic `q_G = 0, p = 25 = b + c` across a full 19-window;
--       - Phase III (`m = 6, c = 29`): pure periodic `q_G = 0, p = 7 = b + 1` across a full 29-window;
--       - Phase IV (`m = 8, c = 39`): single-row freeze `R_6 = 01012` at `n = 39` and exact reset to `R_0 = 01010` at `n = 40..44`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.executable_four_phase_witnesses_k3` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L645-L680

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.executable_four_phase_witnesses_k3 :
    (validSg3Prefix 6 14 wPhase1 58 = true ∧ checkTabPeriod wPhase1 38 5 14 = true) ∧
    (sg3 6 14 37 = 3 ∧ sg3 6 14 42 = 1 ∧ sg3 6 14 36 = 2 ∧ sg3 6 14 41 = 0) ∧
    (validSg3Prefix 6 19 wPhase2 45 = true ∧ checkTabPeriod wPhase2 0 25 19 = true) ∧
    (validSg3Prefix 6 29 wPhase3 37 = true ∧ checkTabPeriod wPhase3 0 7 29 = true) ∧
    (sg3 6 39 39 = 2 ∧ sg3 6 39 40 = 0 ∧ sg3 6 39 41 = 1 ∧
     sg3 6 39 42 = 0 ∧ sg3 6 39 43 = 1 ∧ sg3 6 39 44 = 0) := by sorry
