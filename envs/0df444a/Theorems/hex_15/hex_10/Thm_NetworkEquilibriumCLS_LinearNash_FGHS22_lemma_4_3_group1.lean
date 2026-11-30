-- Prove2me | Theorems.hex_15.hex_10.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_group1
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_group1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:59.783938+00:00
-- url     : https://prove2.me/theorems/151058b7-14b9-457a-8fb6-7a28b3a2240f
-- title:
--   No KKT points in Group 1 squares (FGHS22 Lemma 4.3)
-- statement:
--   Consider a small square in which the arrows at all four corners point right. Let the corner values be $f(0,0)=c$, $f(0,1)=a$, $f(1,0)=d$ and $f(1,1)=b$, and assume
--
--   $$a\ge b+1,\qquad c\ge d+1.$$
--
--   Then the bicubic interpolation satisfies $\partial_x f(x,y)\le -\tfrac12<-0.01$ on all of $[0,1]^2$. In particular the square contains no $0.01$-stationary point.
--
--   This is one of the four case groups in the direct (non-computer-assisted) proof of Lemma 4.3, which shows that the bicubic interpolation does not create spurious $0.01$-KKT points. Every small square of the construction that is not near a solution is a rotation, reflection or negation of one of the four canonical squares.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, proof of Lemma 4.3, Group 1 (p.44, Figure 19)

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem lemma_4_3_group1 (a b c d : ℝ) (h1 : b + 1 ≤ a) (h2 : d + 1 ≤ c) :
    (Sq.mk (mkCorner c .right) (mkCorner a .right) (mkCorner d .right) (mkCorner b .right)).Good := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
