-- Prove2me | Theorems.hex_06.hex_12.Thm_ZFC_pair_inj
-- name    : ZFC.pair_inj
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T23:43:51.017131+00:00
-- url     : https://prove2.me/theorems/061229b7-0458-5e11-8edd-e11288c9b273
-- title:
--   Equality of ordered pairs
-- statement:
--   Two Kuratowski ordered pairs are equal exactly when their components are equal: $\mathrm{pair}\ x\ y = \mathrm{pair}\ x'\ y' \leftrightarrow x = x' \land y = y'$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L688

import Definitions.hex_db.hex_c5.Def_ZFC_pair_prod

universe u

namespace ZFC

theorem pair_inj {x y x' y' : ZFC} : pair x y = pair x' y' ↔ x = x' ∧ y = y' := by sorry

end ZFC
