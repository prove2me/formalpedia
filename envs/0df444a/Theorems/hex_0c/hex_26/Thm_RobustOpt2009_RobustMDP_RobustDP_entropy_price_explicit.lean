-- Prove2me | Theorems.hex_0c.hex_26.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_price_explicit
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_price_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:11:27.864562+00:00
-- url     : https://prove2.me/theorems/0c26a463-30ef-57c1-a91e-ef76b3be9a02
-- title:
--   Explicit price of robustness for the entropy model
-- statement:
--   A fully explicit bound, in terms of the cost data only, on the price of robustness for the entropy uncertainty model.
--
--   Let $M_0$ be a nominal finite-horizon Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$, with fixed positive transition rows $q^a_{ti}\in\Delta_n$; formally $\mathcal P^{(0)}_t(i,a)=\{q^a_{ti}\}$. Let $M$ be the robust model with the same costs and the entropy uncertainty sets of Section 13.2(d) of level $\rho\ge0$:
--   $$
--   \mathcal P_t(i,a)=\{p\in\Delta_n:\ D(p\|q^a_{ti})\le\rho\}.
--   $$
--   Suppose that for a common action the stage costs at two states differ by at most $C_s\ge0$, and the terminal costs differ by at most $T_s$:
--   $$
--   |c_t(i,a)-c_t(k,a)|\le C_s,\qquad |c_N(i)-c_N(k)|\le T_s .
--   $$
--   Then the robust and nominal value functions of (13.3.1) satisfy, for all $t,i$,
--   $$
--   v^{(0)}_t(i)\ \le\ v^*_t(i)\ \le\ v^{(0)}_t(i)+(N-t)^+\,\frac{\sqrt{2\rho}\,(T_s+NC_s)}{2}.
--   $$
--
--   This quantifies the gap between the nominal and robust optimal values reported in Table 13.1. The premium for robustness against entropy-model uncertainty is at most $\sqrt{\rho/2}$ times the horizon times the cross-state variation of the costs, and vanishes as $\rho\to0$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2 uncertainty model (d) entropy, p. 348; Theorem 13.3.1 recursion (13.3.1), pp. 349-350; Table 13.1, p. 354. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_price_explicit {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M.toData = M0.toData) (qn : Fin N → Fin n → Fin m → Fin n → ℝ)
    (hqn : ∀ t i a, qn t i a ∈ stdSimplex ℝ (Fin n)) (hqpos : ∀ t i a j, 0 < qn t i a j)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hrows : ∀ t i a, M.rows t i a =
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / qn t i a j) ≤ ρ})
    (hrows0 : ∀ t i a, M0.rows t i a = {qn t i a})
    (Cs Ts : ℝ) (hCs : 0 ≤ Cs)
    (hc : ∀ t i k a, |M0.cost t i a - M0.cost t k a| ≤ Cs)
    (hT : ∀ i k, |M0.terminal i - M0.terminal k| ≤ Ts) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤ Robust.robustValue M0 t i +
        ((N - t : ℕ) : ℝ) * (Real.sqrt (2 * ρ) * (Ts + N * Cs) / 2) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
