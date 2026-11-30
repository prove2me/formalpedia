-- Prove2me | Theorems.hex_41.hex_22.Thm_OnlineSteinitz_Reduction_pathwise_prefix_bound
-- name    : OnlineSteinitz.Reduction.pathwise_prefix_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:42.219375+00:00
-- url     : https://prove2.me/theorems/41229f44-2866-4fbb-9894-6d4d500e1a72
-- title:
--   Theorem 2.1 (i), pathwise: terminal bounds at all nodes control every prefix
-- statement:
--   Let $E$ be a real normed space, $T\ge1$, and let $v_0,\dots,v_{T-1}$ satisfy $\|v_t\|\le1$. Run Algorithm 1 with any signers and tapes. Suppose that at every internal node $u$ of capacity $m_u$, receiving $x_1,\dots,x_{m_u}$, the proposed signs satisfy
--   $$\Big\|\sum_i\varepsilon_ix_i\Big\|\le V(m_u),\qquad\Big|\sum_i\varepsilon_i\Big|\le W(m_u).$$
--   Then every output prefix $0\le k\le T$ satisfies
--   $$\|\operatorname{res}_k(w)\|\le\sum_{u\in P(k)}\Big(\frac{V(m_u)+W(m_u)}2+\mathbf 1_{\{m_u\text{ odd}\}}\Big),$$
--   where $\operatorname{res}_k(w)=\sum_{j<k}w_j-\frac kT\sum_{j<T}w_j$ is the proportional-prefix residual of the output. This is estimate (2.3) of Theorem 2.1 (i).
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, Theorem 2.1 (i), estimate (2.3) (p.6) and its proof (pp.9–10)

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem pathwise_prefix_bound {T : ℕ} (hT : 0 < T) {E Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (rules : Node T → Signer E Ω) (ω : Node T → Ω) (v : Fin T → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (V W : ℕ → ℝ)
    (hloc : ∀ u ∈ internalNodes T, terminalGood V W u.2.val
      (proposedHistory ((execute rules ω (List.ofFn v)).localHistory u))) :
    prefixGood V W (execute rules ω (List.ofFn v)) := by sorry

end OnlineSteinitz.Reduction
