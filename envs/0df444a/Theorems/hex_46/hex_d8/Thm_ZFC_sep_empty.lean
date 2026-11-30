-- Prove2me | Theorems.hex_46.hex_d8.Thm_ZFC_sep_empty
-- name    : ZFC.sep_empty
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T14:19:16.275539+00:00
-- url     : https://prove2.me/theorems/46d888b3-cd64-5c0d-b2e0-15d962e335dc
-- title:
--   Separating from the empty set
-- statement:
--   Separating any property out of the empty set yields the empty set: $\{x \in \varnothing \mid p\,x\} = \varnothing$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L378

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem sep_empty (p : ZFC → Prop) : (∅ : ZFC).sep p = ∅ := by sorry

end ZFC
