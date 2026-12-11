-- Prove2me | Theorems.hex_31.hex_c2.Thm_Width3Beyond3Tenths_mul_left_comm
-- name    : Width3Beyond3Tenths.mul_left_comm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:20:16.423172+00:00
-- url     : https://prove2.me/theorems/31c2ecc0-1ff2-5fad-9ddd-b7ce4711e1da
-- title:
--   Mul left comm (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.mul_left_comm` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L47-L48

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by sorry
