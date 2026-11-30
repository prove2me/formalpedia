-- Prove2me | Theorems.hex_09.hex_ff.Thm_WatsonPseudodeterminism_MASeparation_LB_goodApprox_of_random
-- name    : WatsonPseudodeterminism.MASeparation.LB.goodApprox_of_random
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:37.364258+00:00
-- url     : https://prove2.me/theorems/09ff0044-d622-5e02-a183-006ca3eb6c99
-- title:
--   Averaging: a good deterministic protocol in the support
-- statement:
--   Let $\mathcal D$ be a distribution over deterministic protocols of depth $\le d$, let $F':X\times Y\to\{0,1\}$ be total and $V\subseteq X\times Y$, and suppose $\Pr_{P\sim\mathcal D}[P(x,y)\ne F'(x,y)]\le\varepsilon$ for every $(x,y)\in V$. Then for any finite $T_1,T_2\subseteq V$ there is a deterministic protocol $P$ in the support of $\mathcal D$ (hence of depth $\le d$) with
--   $$\#\{p\in T_i: P(p)\ne F'(p)\}\le 2\varepsilon|T_i|\qquad(i=1,2).$$
--   This is the standard averaging over the uniform mixture of the uniform distributions on $T_1$ and $T_2$.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §3-§4 ('there exists a deterministic protocol P in the support of D such that ...', pp. 9, 11, 12, 14)

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- Averaging: a random protocol erring with probability at most ε on every valid input has a
deterministic protocol in its support erring on at most a 2ε fraction of each of two finite
sets of valid inputs. -/
theorem goodApprox_of_random {X Y : Type} (D : RandomProtocol X Y) (d : ℕ) (hD : DepthBound D d)
    (F' : X → Y → Bool) (V : Set (X × Y)) (ε : ℝ)
    (hε : ∀ p ∈ V, (D.toOuterMeasure {P | P.eval p.1 p.2 ≠ F' p.1 p.2}).toReal ≤ ε) :
    GoodApprox d F' V ε := by sorry

end WatsonPseudodeterminism.MASeparation.LB
