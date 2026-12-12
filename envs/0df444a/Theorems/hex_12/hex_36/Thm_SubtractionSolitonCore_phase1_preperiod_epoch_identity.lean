-- Prove2me | Theorems.hex_12.hex_36.Thm_SubtractionSolitonCore_phase1_preperiod_epoch_identity
-- name    : SubtractionSolitonCore.phase1_preperiod_epoch_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:51:47.915399+00:00
-- url     : https://prove2.me/theorems/1236595a-5329-5517-bdb4-bbbfdcd2c48c
-- title:
--   Phase1 preperiod epoch identity: Theorem 7 (Exact Soliton-Epoch to Closed-Form Preperiod Identity):
-- statement:
--   Theorem 7 (Exact Soliton-Epoch to Closed-Form Preperiod Identity):
--       The last P-mismatch index `(s_{r-1} * d + (2r - 5)) + 1` where `s_{r-1} = (r - 1)(m + 1) - 1`,
--       `m = q(2k + 1) + r`, `d = 2k - 1` equals `phase1PreperiodP k q r` identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.phase1_preperiod_epoch_identity` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L339-L361

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.phase1_preperiod_epoch_identity (k q r : Int) :
    let d := 2 * k - 1
    let m := q * (2 * k + 1) + r
    let s_last := (r - 1) * (m + 1) - 1
    s_last * d + 2 * (r - 2) = phase1PreperiodP k q r := by sorry
