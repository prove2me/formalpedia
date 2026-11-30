-- Prove2me | Theorems.hex_3a.hex_4c.Thm_RobustOpt2009_RobustMDP_RobustDP_scenario_value_sandwich
-- name    : RobustOpt2009.RobustMDP.RobustDP.scenario_value_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:15.745674+00:00
-- url     : https://prove2.me/theorems/3a4cd088-c3ec-5220-9c69-c53bae689247
-- title:
--   Scenario model: robust value between any fixed-scenario value and the value with more scenarios
-- statement:
--   For the scenario uncertainty model (a), the robust value of Theorem 13.3.1 sits between two bounds. It is at least the nominal value under any fixed selection of scenarios. It is at most the robust value of any enlarged scenario collection.
--
--   Let $M$, $M'$ and $M^0$ be finite-horizon robust Markov decision models with the same costs and terminal costs. For every $(t,i,a)$, let $F_t(i,a)\subseteq F'_t(i,a)$ be finite sets of distributions (scenarios), and suppose
--
--   $$
--   \mathcal P_t(i,a)=\mathrm{Conv}\,F_t(i,a),\qquad\mathcal P'_t(i,a)=\mathrm{Conv}\,F'_t(i,a).
--   $$
--
--   Let $\sigma$ select one scenario $\sigma_t(i,a)\in F_t(i,a)$ for each $(t,i,a)$, and let $M^0$ be the nominal model with singleton sets $\{\sigma_t(i,a)\}$. Then for every stage $t$, componentwise,
--
--   $$
--   v^{*}_t(M^0)\ \le\ v^*_t(M)\ \le\ v^*_t(M').
--   $$
--
--   So committing nature to any one scenario per state-action pair can only lower the robust cost-to-go, and adding scenarios can only raise it. In particular, the robust value dominates every nominal value obtained from one of the scenarios.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 item (a) scenario model P = Conv{p_1,...,p_k}, p. 347; Theorem 13.3.1, recursion (13.3.1), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem scenario_value_sandwich {n m N : ℕ} (M M' M0 : Robust.Model n m N)
    (hD' : M'.toData = M.toData) (hD0 : M0.toData = M.toData)
    (F F' : Fin N → Fin n → Fin m → Finset (Fin n → ℝ))
    (hFF' : ∀ t i a, F t i a ⊆ F' t i a)
    (hM : ∀ t i a, M.rows t i a = convexHull ℝ (↑(F t i a) : Set (Fin n → ℝ)))
    (hM' : ∀ t i a, M'.rows t i a = convexHull ℝ (↑(F' t i a) : Set (Fin n → ℝ)))
    (σ : Robust.Transition n m N) (hσ : ∀ t i a, σ t i a ∈ F t i a)
    (hM0 : ∀ t i a, M0.rows t i a = {σ t i a}) :
    ∀ t : ℕ, Robust.robustValue M0 t ≤ Robust.robustValue M t ∧
      Robust.robustValue M t ≤ Robust.robustValue M' t := by sorry

end RobustOpt2009.RobustMDP.RobustDP
