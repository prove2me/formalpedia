-- Prove2me | Theorems.hex_27.hex_80.Thm_RobustOpt2009_RobustMDP_RobustDP_stationary_safe_approx
-- name    : RobustOpt2009.RobustMDP.RobustDP.stationary_safe_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:22:18.826689+00:00
-- url     : https://prove2.me/theorems/2780c373-0bbe-5c69-8890-925b8b42ef06
-- title:
--   Safe approximation (13.2.3): $\varphi_N\le\psi_N=q^\top v_0$
-- statement:
--   This is the safe-approximation inequality (13.2.3) of Ben-Tal, El Ghaoui and Nemirovski, together with the identification of its right-hand side through the robust Bellman recursion.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, a nonempty finite set of $m$ actions and horizon $N$. Suppose the uncertainty sets do not depend on time: $\mathcal P_t(i,a)=\mathcal R(i,a)$ for all stages $t$. Each $\mathcal R(i,a)$ is a nonempty subset of the probability simplex. Two models of nature are then available.
--
--   1. **Stationary nature.** Nature fixes once and for all rows $p(i,a)\in\mathcal R(i,a)$ and uses them at every stage.
--   2. **Time-varying nature.** Nature may choose $p_t(i,a)\in\mathcal R(i,a)$ independently at every stage $t$.
--
--   For a control policy $u$, a nature policy and a weighting $q\ge0$ of the initial states, let $C_N$ be the expected total cost over the horizon. The stationary and time-varying robust counterparts are
--
--   $$
--   \varphi_N=\min_u\ \sup_{\text{stationary }p} C_N(u,p),\qquad
--   \psi_N=\min_u\ \sup_{\text{time-varying }(p_t)} C_N(u,(p_t)).
--   $$
--
--   **Theorem.** For every weighting $q\ge 0$,
--
--   $$
--   \varphi_N\ \le\ \psi_N\ =\ \sum_i q_i\,v_0(i),
--   $$
--
--   where $v$ is the robust Bellman recursion (13.3.1).
--
--   Thus the time-varying model, which the Bellman recursion solves exactly, is a safe (conservative) approximation of the statistically more natural but computationally harder stationary model.
--
--   **Formalization Note.** The definitions come from `Definitions.Def_RobustOpt2009_RobustMDP_Robust`. Minima over the finitely many control policies are written as `sInf`. The supremum over stationary nature is `sSup` over admissible row choices used at every stage. The inner time-varying supremum is `Robust.worstCost`. Nonemptiness of each $\mathcal R(i,a)$ is assumed explicitly; it also covers the degenerate horizon $N=0$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, inequality (13.2.3) (stationary vs. time-varying uncertainty), p. 349, and Theorem 13.3.1 (psi_N(Pi) = q_0^T v_0), p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem stationary_safe_approx {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (R : Fin n → Fin m → Set (Fin n → ℝ)) (hR : ∀ t i a, M.rows t i a = R i a)
    (hRne : ∀ i a, (R i a).Nonempty) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    sInf (Set.range fun u : Robust.Control n m N =>
        sSup (Set.range fun p : {p : Fin n → Fin m → Fin n → ℝ // ∀ i a, p i a ∈ R i a} =>
          Robust.costFrom M.toData u (fun _ => p.val) 0 q)) ≤
      sInf (Set.range fun u : Robust.Control n m N => Robust.worstCost M u 0 q) ∧
    sInf (Set.range fun u : Robust.Control n m N => Robust.worstCost M u 0 q) =
      ∑ i, q i * Robust.robustValue M 0 i := by sorry

end RobustOpt2009.RobustMDP.RobustDP
