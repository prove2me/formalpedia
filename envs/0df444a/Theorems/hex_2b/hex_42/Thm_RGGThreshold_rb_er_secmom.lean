-- Prove2me | Theorems.hex_2b.hex_42.Thm_RGGThreshold_rb_er_secmom
-- name    : RGGThreshold.rb_er_secmom
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:59.036267+00:00
-- url     : https://prove2.me/theorems/2b42f6da-8444-50ac-a5fc-c5d7d418d1e8
-- title:
--   Second moments of signed subgraph counts in $G(n,p)$
-- statement:
--   For $0\le p\le1$ and $H\sim G(n,p)$:
--
--   $$\mathbb E N_\triangle^2\le n^3p^3,\qquad \mathbb E N_\square^2\le n^4p^4,\qquad \mathbb E N_\diamond^2\le n^4p^5 .$$
--
--   (Indeed the summands $\prod_{e\in F}(A_e-p)$ for distinct edge sets are orthogonal, so $\mathbb E N_\triangle^2=\binom n3(p(1-p))^3$, $\mathbb E N_\square^2=3\binom n4(p(1-p))^4$, $\mathbb E N_\diamond^2=6\binom n4(p(1-p))^5$.)
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §2.1 and §A.3

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_er_secmom (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * signedTri p H Finset.univ ^ 2 ≤
      (n : ℝ) ^ 3 * p ^ 3 ∧
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * signedC4 p H Finset.univ ^ 2 ≤
      (n : ℝ) ^ 4 * p ^ 4 ∧
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * signedDia p H Finset.univ ^ 2 ≤
      (n : ℝ) ^ 4 * p ^ 5 := by sorry

end RGGThreshold
