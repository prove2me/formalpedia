-- Prove2me | Theorems.hex_46.hex_e4.Thm_GMCPBandit_Regret_shortlist_argmax_regret
-- name    : GMCPBandit.Regret.shortlist_argmax_regret
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:12:15.859318+00:00
-- url     : https://prove2.me/theorems/46e44b9c-84fa-5c9c-98d3-a860e9476758
-- title:
--   Regret of the shortlist-then-argmax rule: $\max_k m_k-m_\pi\le e_{i^*}+e_\pi$ when the screening scores are $h/4$-accurate
-- statement:
--   Let $\mathcal K$ be a finite nonempty set of decisions and let $m_k$ be the true expected reward of decision $k$. In an exploitation round the G-MCP-Bandit (box, p. 14) first forms the shortlist
--   $$\Pi=\Big\{i\in\mathcal K:\ \max_{j}r_j-\frac h2\le r_i\Big\}$$
--   from screening scores $r_k$ (computed from the random-sample estimates). It then plays a decision $\pi\in\Pi$ that maximizes final scores $w_k$ (computed from the whole-sample estimates) over $\Pi$, with ties broken by an arbitrary rule.
--
--   Assume:
--   1. $|r_k-m_k|\le h/4$ for every $k$;
--   2. $|w_k-m_k|\le e_k$ for every $k$.
--
--   Then there is an optimal decision $i^*$, $m_{i^*}=\max_km_k$, such that
--   $$\max_km_k-m_\pi\ \le\ e_{i^*}+e_\pi.$$
--
--   Assumption 1 guarantees that an optimal decision survives the screening step; compare the shortlist property (9) on p. 18. The final comparison then loses at most the two estimation errors, which is the inequality behind (EC.41) and (EC.45) in the proof of Theorem 1. Combined with the margin condition A.2, it turns estimation accuracy of the whole-sample estimates into a quadratic bound on the expected regret of an exploitation round.
--
--   **Formalization Note** The tie-breaking rule is any `tb` with `IsArgmaxRule tb`; the maximum is `⨆ k, m k`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 14 (G-MCP-Bandit box: shortlist Π_t and argmax over whole-sample estimates); p. 18, display (9); pp. ec6–ec7, proof of Theorem 1, (EC.41) and (EC.45)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Regret of one exploitation round** (the shortlist property (9), p. 18, and the comparison
(EC.41)/(EC.45) in the proof of Theorem 1). Let `m_k` be the true expected rewards, `r_k` screening
scores with `|r_k − m_k| ≤ h/4`, and `w_k` final scores with `|w_k − m_k| ≤ e_k`. Let
`Π = {i : max_j r_j − h/2 ≤ r_i}` and let `π` maximize `w` over `Π` (tie-breaking rule `tb`). Then
some optimal decision `i*` (`m_{i*} = max_k m_k`) satisfies `max_k m_k − m_π ≤ e_{i*} + e_π`. -/
theorem shortlist_argmax_regret {K : ℕ} [NeZero K] (tb : ArgmaxRule K) (htb : IsArgmaxRule tb)
    (m r w e : Fin K → ℝ) (h : ℝ) (hr : ∀ k, |r k - m k| ≤ h / 4) (hw : ∀ k, |w k - m k| ≤ e k) :
    ∃ i, m i = (⨆ k, m k) ∧
      (⨆ k, m k) - m (tb w (Finset.univ.filter (fun i => (⨆ j, r j) - h / 2 ≤ r i))) ≤
        e i + e (tb w (Finset.univ.filter (fun i => (⨆ j, r j) - h / 2 ≤ r i))) := by sorry

end GMCPBandit.Regret
