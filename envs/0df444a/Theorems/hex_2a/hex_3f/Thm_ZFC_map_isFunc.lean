-- Prove2me | Theorems.hex_2a.hex_3f.Thm_ZFC_map_isFunc
-- name    : ZFC.map_isFunc
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T00:22:16.325136+00:00
-- url     : https://prove2.me/theorems/2a3f0777-c4e4-53db-a50d-6c4edd6bc95f
-- title:
--   The graph of $f$ is a ZFC function $x \to y$ exactly when $f$ lands in $y$
-- statement:
--   The graph $\mathrm{map}\ f\ x$ is a set-function $x \to y$ (satisfies $\mathrm{IsFunc}\ x\ y$) if and only if $f\,z \in y$ for every $z \in x$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L735

import Definitions.hex_4e.hex_f0.Def_ZFC_image_map

universe u

namespace ZFC

theorem map_isFunc {f : ZFC → ZFC} [Definable₁ f] {x y : ZFC} : IsFunc x y (map f x) ↔ ∀ z ∈ x, f z ∈ y := by sorry

end ZFC
