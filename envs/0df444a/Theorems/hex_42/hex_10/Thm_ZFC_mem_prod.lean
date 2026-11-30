-- Prove2me | Theorems.hex_42.hex_10.Thm_ZFC_mem_prod
-- name    : ZFC.mem_prod
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T23:51:09.261404+00:00
-- url     : https://prove2.me/theorems/42100016-06e0-5bfc-ace3-f9e835bdd0f6
-- title:
--   Membership in the Cartesian product
-- statement:
--   The Cartesian product $x \times y$ contains exactly the ordered pairs $\mathrm{pair}\ a\ b$ with $a \in x$ and $b \in y$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L696

import Definitions.hex_db.hex_c5.Def_ZFC_pair_prod

universe u

namespace ZFC

theorem mem_prod {x y z : ZFC.{u}} : z ∈ prod x y ↔ ∃ a ∈ x, ∃ b ∈ y, z = pair a b := by sorry

end ZFC
