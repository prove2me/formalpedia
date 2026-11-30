-- Prove2me | Theorems.hex_0c.hex_3e.Thm_LefebvreVariations_minkowski_hlawka_dim_three
-- name    : LefebvreVariations.minkowski_hlawka_dim_three
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:50:07.474666+00:00
-- url     : https://prove2.me/theorems/0c3ee204-c353-5ef8-8c7b-428e4d44ec8c
-- title:
--   Lefebvre's variations, No. 344 — on a theme by Minkowski and Hlawka: on a theme by Minkowski and Hlawka: the Minkowski-Hlawka lattice packing bound in dimension 3
-- statement:
--   Let $\Delta^{L}_{3}$ be the lattice packing constant of $\mathbb R^{3}$: the supremum of the densities of the packings formed by the points of an additive subgroup $L\subset\mathbb R^{3}$ that spans $\mathbb R^{3}$ and has minimal distance at least $2$. Then
--   $$
--   \Delta^{L}_{3}\;\ge\;\frac{\zeta(3)}{2^{3-1}}=\frac{\zeta(3)}{4}\approx0.3005.
--   $$
--
--   This is the case $d=3$ of the Minkowski-Hlawka lower bound $\Delta^L_d\ge\zeta(d)/2^{d-1}$ for every $d\ge2$, which is open on the platform for general $d$. The bound is far from sharp in low dimension, where the face-centred cubic lattice has density $\pi/\sqrt{18}\approx 0.7405$.
--
--   **Formalization Note** The statement is the parent `SpherePackingBeyond.minkowski_hlawka` with `d` replaced by the numeral 3: `ENNReal.ofReal ((∑' n : ℕ, 1 / (n + 1) ^ 3) / 2 ^ (3 - 1)) ≤ latticePackingConstant 3`, using the platform definition `latticePackingConstant` of `Def_TenChallenges_SpherePacking`. The series is $\zeta(3)$.
--
--   **Why this is a variation.** Fixed-parameter case, not a half of an equivalence: the parent SpherePackingBeyond.minkowski_hlawka quantifies over every d >= 2, and this asks only for d = 3, so it is strictly more specific. Its truth follows from the Minkowski-Hlawka theorem (Hlawka 1943, cited from memory) and, independently, from the numerical comparison zeta(3)/2^(3-1) < the classical face-centred cubic lattice density; neither source was fully checked beyond the numerics. Not a formal consequence of any proved platform theorem found by search.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Minkowski-Hlawka theorem: E. Hlawka, Zur Geometrie der Zahlen, Math. Z. 49 (1943) 285-312 (cited from memory, not read; page numbers unverified). Case d=3 only; the value of the right-hand side is zeta(3)/2^(3-1) = 0.3005, below the classical lattice density pi/sqrt18 = 0.7405 (face-centred cubic lattice, Gauss 1840). The lattice density pi sqrt2/6 = pi/sqrt18 for d=3 was read in the table of E. W. Weisstein, 'Hypersphere Packing', MathWorld, on 27 Nov 2026 (Kepler, Lagrange, Gauss); the Hlawka reference is cited from memory. The parent's formalization (platform `latticePackingConstant`) was read and is faithful to the statement of the theorem.

import Mathlib
import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
import Definitions.hex_2c.hex_ad.Def_SpherePackingBeyond_D4

set_option autoImplicit false

namespace LefebvreVariations

/-- **Minkowski-Hlawka in dimension three:** `zeta(3)/4 <= Delta^L_3`, the case `d = 3` of the parent. -/
theorem minkowski_hlawka_dim_three :
    ENNReal.ofReal ((∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 3)) / (2 : ℝ) ^ (3 - 1)) ≤ latticePackingConstant 3 := by
  sorry

end LefebvreVariations
