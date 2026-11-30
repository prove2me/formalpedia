-- Prove2me | Theorems.hex_06.hex_33.Thm_ZFC_pair_injective
-- name    : ZFC.pair_injective
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T23:38:25.958202+00:00
-- url     : https://prove2.me/theorems/0633fea3-860e-5b07-9cef-ec23ba5d711f
-- title:
--   Kuratowski pairs are injective
-- statement:
--   The Kuratowski pairing $(x, y) \mapsto \{\{x\}, \{x, y\}\}$ is injective in each argument: $\mathrm{pair}\ x\ y = \mathrm{pair}\ x'\ y'$ implies $x = x'$ and $y = y'$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L675

import Definitions.hex_db.hex_c5.Def_ZFC_pair_prod

universe u

namespace ZFC

theorem pair_injective : Function.Injective2 pair := by sorry

end ZFC
