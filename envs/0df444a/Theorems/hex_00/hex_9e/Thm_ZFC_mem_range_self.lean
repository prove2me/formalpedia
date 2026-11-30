-- Prove2me | Theorems.hex_00.hex_9e.Thm_ZFC_mem_range_self
-- name    : ZFC.mem_range_self
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T17:28:51.713614+00:00
-- url     : https://prove2.me/theorems/009e314a-74f8-5c49-b047-fe7413663e45
-- title:
--   Every value lies in the range
-- statement:
--   Every value of a family $f : \alpha \to \mathsf{ZFC}$ belongs to its range: $f\,a \in \mathrm{range}\ f$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L635

import Definitions.hex_58.hex_59.Def_ZFC_range_iUnion
import Mathlib.Logic.Small.Basic

universe u

variable {α : Type*} [Small.{u} α]

namespace ZFC

theorem mem_range_self (f : α → ZFC.{u}) (a : α) : f a ∈ range f := by sorry

end ZFC
