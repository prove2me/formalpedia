-- Prove2me | Theorems.hex_1c.hex_c8.Thm_ZFC_mem_union
-- name    : ZFC.mem_union
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T16:05:21.563593+00:00
-- url     : https://prove2.me/theorems/1cc87173-f43d-45e4-8637-34623073ddf2
-- title:
--   Membership in a binary union
-- statement:
--   For ZFC sets, $z \in x \cup y \leftrightarrow z \in x \lor z \in y$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

variable {x y z : ZFC.{u}}

namespace ZFC

theorem mem_union : z ∈ x ∪ y ↔ z ∈ x ∨ z ∈ y := by sorry

end ZFC
