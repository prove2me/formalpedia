-- Prove2me | Theorems.hex_24.hex_65.Thm_LefebvreVariations_sphere_packing_constant_dim6_lower
-- name    : LefebvreVariations.sphere_packing_constant_dim6_lower
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:48:19.237429+00:00
-- url     : https://prove2.me/theorems/246512fb-5d56-4bae-83cc-78179397d27f
-- title:
--   Lefebvre's variations, No. 331 — on a theme by Conway and Sloane: on a theme by Conway and Sloane: the sphere-packing constant in dimension 6 is at least that of the E_6 lattice packing
-- statement:
--   Let $\Delta_{6}$ denote the sphere-packing constant of $\mathbb R^{6}$: the supremum, over all sets $C\subset\mathbb R^{6}$ whose points are pairwise at distance at least $2$ (so the unit balls centred at $C$ have disjoint interiors), of the upper density
--   $$
--   \limsup_{R\to\infty}\frac{\operatorname{vol}\Bigl(\bigcup_{x\in C}B(x,1)\cap B(0,R)\Bigr)}{\operatorname{vol}\bigl(B(0,R)\bigr)}.
--   $$
--   Then
--   $$
--   \Delta_{6}\;\ge\;\frac{\pi^3}{48\sqrt3}\;\approx\;0.3730.
--   $$
--
--   The densest known packing of $\mathbb R^{6}$ comes from the $E_6$ lattice, and the equality $\Delta_{6}=\frac{\pi^3}{48\sqrt3}$ is an open problem. The statement above is the lower half of that equality: it only asks for a packing of this density, not for the matching upper bound.
--
--   **Formalization Note** The statement uses the platform definition `spherePackingConstant` of `Def_TenChallenges_SpherePacking` (values in `ENNReal`) and reads `ENNReal.ofReal (π ^ 3 / (48 * √3)) ≤ spherePackingConstant 6`, that is, the parent's right-hand side with `=` weakened to `≥`.
--
--   **Why this is a variation.** Lower half only: this asserts Delta_6 >= 0.3730.. (the density of the E_6 lattice packing), while the parent SpherePackingBeyond.dim6_optimal asserts the equality Delta_6 = that value, so it also contains the matching upper bound over all packings, which is open and is not claimed here. The truth rests on the classical lattice density (MathWorld table, Conway-Sloane Chapter 1, the former read, the latter cited from memory), and the parent's formalization of packings and densities was checked to be the standard one. It is strictly weaker than the parent, and not a formal consequence of a proved platform theorem.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Densities of the densest lattice packings in dimensions 4 to 7 as printed in the table of E. W. Weisstein, 'Hypersphere Packing', MathWorld (https://mathworld.wolfram.com/HyperspherePacking.html), read on 27 Nov 2026: delta_5 = pi^2 sqrt2/30 (= pi^2/(15 sqrt2)), delta_6 = pi^3 sqrt3/144 (= pi^3/(48 sqrt3)), delta_7 = pi^3/105. The lattices are D_5, E_6, E_7 (J. H. Conway and N. J. A. Sloane, Sphere Packings, Lattices and Groups, Springer, Chapter 1; cited from memory, table and page not checked). The platform formalization of the parent (SpherePackingBeyond.dim{d}_optimal, definitions Def_TenChallenges_SpherePacking: unit packing = centres at pairwise distance >= 2, upper density = limsup of the filled fraction of B(0,R)) was read and is the standard notion.

import Mathlib
import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
import Definitions.hex_2c.hex_ad.Def_SpherePackingBeyond_D4

set_option autoImplicit false

namespace LefebvreVariations

/-- **Lower half of `Delta_6 = pi^3/(48 sqrt 3)`.** The `E_6` lattice packing reaches this density; the parent also asserts the upper bound. -/
theorem sphere_packing_constant_dim6_lower :
    ENNReal.ofReal (Real.pi ^ 3 / (48 * Real.sqrt 3)) ≤ spherePackingConstant 6 := by
  sorry

end LefebvreVariations
