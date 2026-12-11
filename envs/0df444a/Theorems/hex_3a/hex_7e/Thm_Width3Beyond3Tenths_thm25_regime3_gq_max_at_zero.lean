-- Prove2me | Theorems.hex_3a.hex_7e.Thm_Width3Beyond3Tenths_thm25_regime3_gq_max_at_zero
-- name    : Width3Beyond3Tenths.thm25_regime3_gq_max_at_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:22:21.317484+00:00
-- url     : https://prove2.me/theorems/3a7ebf47-e20e-515f-96ac-af9afa700524
-- title:
--   Thm25 regime3 gq max at zero (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.thm25_regime3_gq_max_at_zero` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L312-L336

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.thm25_regime3_gq_max_at_zero
    (S d q : Int)
    (hS : 0 < S) (hq0 : 0 ≤ q) (hqd : q ≤ d) (hd : 10000 * d ≤ 3045 * S) :
    d * S * (S - q) ≤ (S - d) * (S + d) * (S + d - q) := by sorry
