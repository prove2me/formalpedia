-- Prove2me | Theorems.hex_27.hex_f1.Thm_SubtractionSolitonCore_phase1_superlinear_c32_bound
-- name    : SubtractionSolitonCore.phase1_superlinear_c32_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:52:30.278463+00:00
-- url     : https://prove2.me/theorems/27f12218-0b44-5258-ae23-7c3d55e378ea
-- title:
--   Phase1 superlinear c32 bound: Theorem 9 (Exact Superlinear `Θ(c^{3/2})` Lower Barrier `2 q_P² > c³` for ALL `k ≥ 5`):
-- statement:
--   Theorem 9 (Exact Superlinear `Θ(c^{3/2})` Lower Barrier `2 q_P² > c³` for ALL `k ≥ 5`):
--       Along the critical diagonal `m = k`, `2 * (2k³ - k² - 2k - 2)² > (2k² - k - 1)³`
--       holds strictly for every integer `k ≥ 5` (establishing `q_P > (1/√2) c^{3/2}`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.phase1_superlinear_c32_bound` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L479-L500

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.phase1_superlinear_c32_bound (k : Int) (hk : 5 ≤ k) :
    let c := 2 * k * k - k - 1
    let qP := 2 * k * k * k - k * k - 2 * k - 2
    c * c * c < 2 * qP * qP := by sorry
