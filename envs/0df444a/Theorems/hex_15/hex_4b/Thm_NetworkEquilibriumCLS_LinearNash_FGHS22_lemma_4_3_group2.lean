-- Prove2me | Theorems.hex_15.hex_4b.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_group2
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_group2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:15.032637+00:00
-- url     : https://prove2.me/theorems/154bcfff-61eb-4848-bff3-abd27289ca9c
-- title:
--   No KKT points in Group 2 squares (FGHS22 Lemma 4.3)
-- statement:
--   Consider a small square whose bottom corners $(0,0),(1,0)$ carry upward arrows and whose top corners $(0,1),(1,1)$ carry rightward arrows. Let the corner values be $f(0,0)=c$, $f(0,1)=a$, $f(1,0)=d$ and $f(1,1)=b$, and assume
--
--   $$a\ge b+1,\quad c\ge a+1,\quad d\ge b+1,\quad c\ge d-1.$$
--
--   Then the bicubic interpolation has no $0.01$-stationary point in $[0,1]^2$:
--
--   1. $\partial_y f\le-\tfrac16$ for $y\le 2/3$;
--   2. $\partial_x f\le-\tfrac13$ for $y\ge 2/3$.
--
--   This is one of the four case groups in the direct (non-computer-assisted) proof of Lemma 4.3, which shows that the bicubic interpolation does not create spurious $0.01$-KKT points. Every small square of the construction that is not near a solution is a rotation, reflection or negation of one of the four canonical squares.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, proof of Lemma 4.3, Group 2 (p.44–45, Figure 19)

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem lemma_4_3_group2 (a b c d : ℝ) (h1 : b + 1 ≤ a) (h2 : a + 1 ≤ c) (h3 : b + 1 ≤ d)
    (h4 : d - 1 ≤ c) :
    (Sq.mk (mkCorner c .up) (mkCorner a .right) (mkCorner d .up) (mkCorner b .right)).Good := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
