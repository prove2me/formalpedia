-- Prove2me | Theorems.hex_18.hex_2e.Thm_ZFC_sep_subset
-- name    : ZFC.sep_subset
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T14:25:08.181511+00:00
-- url     : https://prove2.me/theorems/182e9664-1664-55d2-a7ef-4c7e7eccd614
-- title:
--   A separation is contained in its base set
-- statement:
--   The separation $\{x \in a \mid p\,x\}$ is a subset of $a$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L381

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem sep_subset {x : ZFC.{u}} {p : ZFC.{u} → Prop} : ZFC.sep p x ⊆ x := by sorry

end ZFC
