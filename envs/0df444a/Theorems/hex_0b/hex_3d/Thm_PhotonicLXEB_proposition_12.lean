-- Prove2me | Theorems.hex_0b.hex_3d.Thm_PhotonicLXEB_proposition_12
-- name    : PhotonicLXEB.proposition_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:10.823992+00:00
-- url     : https://prove2.me/theorems/0b3d7ba4-e177-5d35-97cf-a476e64f1010
-- title:
--   Proposition 12: explicit two-sided bounds on $\mathrm{AC}_{\mathrm{SBS}}(m,n,m)$
-- statement:
--   For $m\ge3$ and $n\ge12$,
--   $$\frac{\sqrt2\,n(m-1)}{24\sqrt{(3m+2n)(2m+3n)}}\le\mathrm{AC}_{\mathrm{SBS}}(m,n,m)\le\frac{3(m-1)}4\sqrt{\frac{2\pi}{m-2}}+3(m-1)\sqrt{\frac nm}.\qquad(\mathrm{D78})$$
--   The "In particular" consequence (D79) is Proposition 6, a separate item.
--
--   Differences from the source: none.
-- source:
--   arXiv:2604.15258v2, Proposition 12, p. 44

import Mathlib
import Definitions.hex_11.hex_69.Def_PhotonicLXEB_sbs

namespace PhotonicLXEB

/-- **Proposition 12**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 12, Eq. (D78), p. 44. For `m ≥ 3` and `n ≥ 12`, Scattershot Boson Sampling with `d = m`
sources satisfies
`√2 n(m − 1) / (24 √((3m + 2n)(2m + 3n))) ≤ AC_SBS(m, n, m) ≤ 3(m − 1)/4 · √(2π/(m − 2)) + 3(m − 1)√(n/m)`. -/
theorem proposition_12 (m n : ℕ) (hm : 3 ≤ m) (hn : 12 ≤ n) :
    Real.sqrt 2 * n * ((m : ℝ) - 1) /
        (24 * Real.sqrt ((3 * (m : ℝ) + 2 * n) * (2 * (m : ℝ) + 3 * n))) ≤ acSBS m n m ∧
      acSBS m n m ≤
        3 * ((m : ℝ) - 1) / 4 * Real.sqrt (2 * Real.pi / ((m : ℝ) - 2)) +
          3 * ((m : ℝ) - 1) * Real.sqrt ((n : ℝ) / m) := by sorry

end PhotonicLXEB
