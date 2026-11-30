-- Prove2me | Theorems.hex_28.hex_79.Thm_RobustOpt2009_RobustMDP_RobustDP_ellipsoid_price_of_robustness
-- name    : RobustOpt2009.RobustMDP.RobustDP.ellipsoid_price_of_robustness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:57:11.585132+00:00
-- url     : https://prove2.me/theorems/28790bba-8cfa-5b35-8486-484cf180ddb6
-- title:
--   Price of robustness for the ellipsoidal model is $O(\rho)$
-- statement:
--   The price of robustness for the ellipsoidal uncertainty model is linear in the radius $\rho$.
--
--   Let $M_0$ be a nominal finite-horizon Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$, whose transition rows are fixed distributions $q^a_{ti}\in\Delta_n$; formally $\mathcal P^{(0)}_t(i,a)=\{q^a_{ti}\}$. Let $M$ be the robust model with the same costs and the ellipsoidal uncertainty sets of Section 13.2(e) of radius $\rho\ge0$:
--   $$
--   \mathcal P_t(i,a)=\big\{p\in\Delta_n:\ (p-q^a_{ti})^TH^a_{ti}(p-q^a_{ti})\le\rho^2\big\},
--   $$
--   where the matrices are uniformly bounded below, $z^TH^a_{ti}z\ge c\,\|z\|_2^2$ for all $z$, with $c>0$. Let $v^{(0)}$ and $v^*$ be the value functions of (13.3.1) for $M_0$ and $M$, and suppose $|v^{(0)}_s(j)|\le B$ for all $s,j$. Then for all $t$ and $i$,
--   $$
--   v^{(0)}_t(i)\ \le\ v^*_t(i)\ \le\ v^{(0)}_t(i)+(N-t)^+\,\rho\sqrt{n/c}\;B .
--   $$
--
--   Ellipsoidal models arise as second-order approximations of the likelihood model (Example 13.2.1). In contrast with the $O(\sqrt\rho)$ behaviour of the entropy and likelihood models, the robustness premium of the ellipsoidal model scales linearly with its radius.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2 uncertainty model (e) ellipsoidal, p. 348, and Example 13.2.1; Theorem 13.3.1 recursion (13.3.1), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem ellipsoid_price_of_robustness {n m N : ℕ} [Nonempty (Fin m)] (M M0 : Robust.Model n m N)
    (hD : M.toData = M0.toData) (qn : Fin N → Fin n → Fin m → Fin n → ℝ)
    (H : Fin N → Fin n → Fin m → Matrix (Fin n) (Fin n) ℝ) (c ρ : ℝ) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hHc : ∀ t i a (z : Fin n → ℝ), c * ∑ j, z j ^ 2 ≤ ∑ k, ∑ j, z k * H t i a k j * z j)
    (hqn : ∀ t i a, qn t i a ∈ stdSimplex ℝ (Fin n))
    (hrows : ∀ t i a, M.rows t i a =
      {p | p ∈ stdSimplex ℝ (Fin n) ∧
        ∑ k, ∑ j, (p k - qn t i a k) * H t i a k j * (p j - qn t i a j) ≤ ρ ^ 2})
    (hrows0 : ∀ t i a, M0.rows t i a = {qn t i a})
    (B : ℝ) (hB : ∀ s j, |Robust.robustValue M0 s j| ≤ B) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M0 t i ≤ Robust.robustValue M t i ∧
      Robust.robustValue M t i ≤
        Robust.robustValue M0 t i + ((N - t : ℕ) : ℝ) * (ρ * Real.sqrt (n / c) * B) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
