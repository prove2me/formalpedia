-- Prove2me | Theorems.hex_0c.hex_56.Thm_ZFC_mem_sep
-- name    : ZFC.mem_sep
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T14:13:39.57056+00:00
-- url     : https://prove2.me/theorems/0c563cf6-63ae-5f9c-8094-ee177fa153ed
-- title:
--   Membership in a separation
-- statement:
--   Separation behaves as expected: $y \in \{x \in a \mid p\,x\} \leftrightarrow y \in a \land p\,y$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L372

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem mem_sep {p : ZFC.{u} → Prop} {x y : ZFC.{u}} : y ∈ ZFC.sep p x ↔ y ∈ x ∧ p y := by sorry

end ZFC
