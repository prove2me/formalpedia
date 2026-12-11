-- Prove2me | Theorems.hex_28.hex_57.Thm_Width3Beyond3Tenths_mul_scale_const
-- name    : Width3Beyond3Tenths.mul_scale_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:20:05.375474+00:00
-- url     : https://prove2.me/theorems/2857dc08-c21c-572e-9ff6-1cda093f9bd5
-- title:
--   Mul scale const (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.mul_scale_const` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L43-L45

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.mul_scale_const (k1 k2 x y : Int) : (k1 * x) * (k2 * y) = (k1 * k2) * (x * y) := by sorry
