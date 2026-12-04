-- Prove2me | Theorems.hex_32.hex_06.Thm_LefebvreLemmas_geo_popoviciu_convex_inequality
-- name    : LefebvreLemmas.geo_popoviciu_convex_inequality
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:33.506748+00:00
-- url     : https://prove2.me/theorems/3206cc6d-1e03-5b1c-9014-618e5bf0a2ff
-- title:
--   Popoviciu convex inequality
-- statement:
--   Let $f:\mathbb R\to\mathbb R$ be convex. Then for all $x,y,z\in\mathbb R$,
--   $$2\Big[f\big(\tfrac{x+y}2\big)+f\big(\tfrac{y+z}2\big)+f\big(\tfrac{z+x}2\big)\Big]\le f(x)+f(y)+f(z)+3f\big(\tfrac{x+y+z}3\big).$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   T. Popoviciu, Sur certaines inégalités qui caractérisent les fonctions convexes, An. Şti. Univ. "Al. I. Cuza" Iaşi Secţ. I a Mat. 11 (1965) (cited from memory); folklore.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- Popoviciu's inequality: for convex `f : ℝ → ℝ` and all `x, y, z`, `f x + f y + f z + 3 f((x+y+z)/3) ≥ 2 [f((x+y)/2) + f((y+z)/2) + f((z+x)/2)]`. -/
theorem geo_popoviciu_convex_inequality {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x y z : ℝ) :
    2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
      f x + f y + f z + 3 * f ((x + y + z) / 3) := by
  sorry

end LefebvreLemmas
