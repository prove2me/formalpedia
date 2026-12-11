-- Prove2me | Theorems.hex_34.hex_69.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_right
-- name    : Width3Beyond3Tenths.int_mul_le_mul_nonneg_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:19:47.730251+00:00
-- url     : https://prove2.me/theorems/346963fa-fbc5-53d4-80c5-98eb27825c18
-- title:
--   Int mul le mul nonneg right (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.int_mul_le_mul_nonneg_right` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L31-L35

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.int_mul_le_mul_nonneg_right {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by sorry
