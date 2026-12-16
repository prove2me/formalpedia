-- Prove2me | Theorems.hex_35.hex_fa.Thm_PhotonicLXEB_lemma_4
-- name    : PhotonicLXEB.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:03.895483+00:00
-- url     : https://prove2.me/theorems/35faf271-5386-5197-b21b-1fc988e6b3dd
-- title:
--   Lemma 4: $\mathrm{AC}(m,n)\le 8m/n+9$ for $m\ge n\ge1$, $m\ge2$
-- statement:
--   For all $m\ge n\ge1$ with $m\ge2$, the anticoncentration score of the collision-free input satisfies
--   $$\mathrm{AC}(m,n)=|\mathcal S_{m,n}|\,\mathrm{LXE}^{(n)}_{\mathrm{ref}}(|\mathbf n_0\rangle\langle\mathbf n_0|)\le\frac{8m}n+9.$$
--
--   Differences from the source: none.
-- source:
--   arXiv:2604.15258v2, Lemma 4, p. 37

import Mathlib
import Definitions.hex_92.hex_ce.Def_PhotonicLXEB_AC

namespace PhotonicLXEB

/-- **Lemma 4**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Lemma 4,
Eq. (D1), p. 37. For all `m ≥ n ≥ 1` and `m ≥ 2`, the anticoncentration score of the collision-free
input satisfies `AC(m, n) ≤ 8m/n + 9`. -/
theorem lemma_4 (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (hm : 2 ≤ m) :
    AC m n ≤ 8 * (m : ℝ) / n + 9 := by sorry

end PhotonicLXEB
