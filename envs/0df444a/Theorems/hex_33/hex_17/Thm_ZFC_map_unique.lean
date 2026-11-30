-- Prove2me | Theorems.hex_33.hex_17.Thm_ZFC_map_unique
-- name    : ZFC.map_unique
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T00:16:20.793389+00:00
-- url     : https://prove2.me/theorems/331765fc-bcdb-5595-828a-26ad742a12e7
-- title:
--   Graphs are functional
-- statement:
--   If $z \in x$ then there is a *unique* $w$ with $\mathrm{pair}\ z\ w \in \mathrm{map}\ f\ x$ (namely $w = f\,z$): the graph of a function is a functional relation.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L727

import Definitions.hex_4e.hex_f0.Def_ZFC_image_map

universe u

namespace ZFC

theorem map_unique {f : ZFC.{u} → ZFC.{u}} [Definable₁ f] {x z : ZFC.{u}} (zx : z ∈ x) : ∃! w, pair z w ∈ map f x := by sorry

end ZFC
