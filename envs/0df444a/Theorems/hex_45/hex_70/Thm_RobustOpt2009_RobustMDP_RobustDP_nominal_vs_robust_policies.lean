-- Prove2me | Theorems.hex_45.hex_70.Thm_RobustOpt2009_RobustMDP_RobustDP_nominal_vs_robust_policies
-- name    : RobustOpt2009.RobustMDP.RobustDP.nominal_vs_robust_policies
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:35:30.954246+00:00
-- url     : https://prove2.me/theorems/457019bc-8b2d-5f77-bbfe-5634155626a4
-- title:
--   Table 13.2 orderings: robust vs nominal policy under nominal and worst-case transitions
-- statement:
--   This is the qualitative content of Table 13.2. The robust policy beats the nominal policy against the worst case; the nominal policy beats the robust policy under nominal transitions; and each policy does no worse under nominal transitions than in its worst case.
--
--   Let $M$ be a finite-horizon robust Markov decision model with uncertainty sets $\mathcal P_t(i,a)$. Let $M^0$ be a model with the same costs and terminal costs and smaller uncertainty sets $\mathcal P^0_t(i,a)\subseteq\mathcal P_t(i,a)$. For example, $M^0$ may be the nominal model with singletons $\{p^n_t(i,a)\}$. Let $u^R$ be greedy, hence optimal, for the robust recursion (13.3.1) of $M$, and $u^N$ greedy for that of $M^0$. Write $v^u$ and $v^{0,u}$ for the worst-case values (13.3.4) of a strategy $u$ in $M$ and $M^0$. Then for every stage $t$ and state $i$:
--
--   1. $v^{u^R}_t(i)\le v^{u^N}_t(i)$: in the worst case, the robust policy is at least as good as the nominal one;
--   2. $v^{0,u^N}_t(i)\le v^{0,u^R}_t(i)$: under nominal uncertainty, the nominal policy is at least as good as the robust one;
--   3. $v^{0,u^R}_t(i)\le v^{u^R}_t(i)$ and $v^{0,u^N}_t(i)\le v^{u^N}_t(i)$: each policy's nominal cost is at most its worst-case cost.
--
--   In Table 13.2 (good weather at departure), the robust policy costs $15.705$ in the worst case against $15.808$ for the nominal policy (item 1). Under nominal transitions the nominal policy costs $14.594$ against $15.425$ for the robust policy (item 2). Every row increases from the nominal to the worst-case column (item 3).
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1 with (13.3.1)-(13.3.4), pp. 349-350; Tables 13.1 and 13.2 (nominal vs robust routing under nominal and worst-case weather transition probabilities), pp. 354, 356. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem nominal_vs_robust_policies {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M0.toData = M.toData) (hrows : ∀ t i a, M0.rows t i a ⊆ M.rows t i a)
    (uR uN : Robust.Control n m N) (hR : Robust.Greedy M uR) (hN : Robust.Greedy M0 uN)
    (t : ℕ) (i : Fin n) :
    Robust.policyValue M uR t i ≤ Robust.policyValue M uN t i ∧
    Robust.policyValue M0 uN t i ≤ Robust.policyValue M0 uR t i ∧
    Robust.policyValue M0 uR t i ≤ Robust.policyValue M uR t i ∧
    Robust.policyValue M0 uN t i ≤ Robust.policyValue M uN t i := by sorry

end RobustOpt2009.RobustMDP.RobustDP
