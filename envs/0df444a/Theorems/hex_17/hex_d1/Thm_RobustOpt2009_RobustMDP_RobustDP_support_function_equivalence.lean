-- Prove2me | Theorems.hex_17.hex_d1.Thm_RobustOpt2009_RobustMDP_RobustDP_support_function_equivalence
-- name    : RobustOpt2009.RobustMDP.RobustDP.support_function_equivalence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:03:37.94614+00:00
-- url     : https://prove2.me/theorems/17d17384-f327-5c6d-9a1f-5b35b0e622f9
-- title:
--   Robust values depend on the uncertainty sets only through their support functions
-- statement:
--   The robust Bellman recursion sees the uncertainty sets only through their support functions: two models whose uncertainty sets have the same row maxima for every value vector have identical robust and worst-case policy value functions.
--
--   Let $M$ and $M'$ be finite-horizon robust Markov decision models with $n$ states, $m$ actions and horizon $N$, sharing the same stage costs $c_t(i,a)$ and terminal cost $c_N$, with rectangular uncertainty sets $\mathcal P_t(i,a)$ and $\mathcal P'_t(i,a)$ (nonempty closed subsets of the probability simplex $\Delta_n$). Assume that the two families of sets have the same support functions:
--
--   $$
--   \sup_{p\in\mathcal P_t(i,a)}\ \sum_{j}p(j)\,v(j)\;=\;\sup_{p\in\mathcal P'_t(i,a)}\ \sum_{j}p(j)\,v(j)\qquad\text{for all } t<N,\ i,\ a,\ v\in\mathbb R^n .
--   $$
--
--   Then
--
--   1. the robust value functions of (13.3.1) coincide: $v^*_t=v'^*_t$ for all $t$;
--   2. for every control strategy $u$, the worst-case value functions of (13.3.4) coincide: $v^u_t=v'^u_t$ for all $t$.
--
--   Each step of the backward recursion requires only the $mn$ maximizations of a linear form over the sets $\mathcal P_t(i,a)$. Any two uncertainty models with the same support functions — for instance a set and its convex hull, or a polytope and its vertex set — therefore lead to the same Robust Counterpart. One may thus replace the uncertainty sets by any computationally convenient representation of their convex hulls.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1 recursions (13.3.1), (13.3.4), pp. 349-350; Section 13.3.1 'Tractability Issues' (recursion intact when sets are extended to convex hulls), p. 351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem support_function_equivalence {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M.toData = M'.toData)
    (hs : ∀ (t : Fin N) (i : Fin n) (a : Fin m) (v : Fin n → ℝ),
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' M.rows t i a) =
        sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' M'.rows t i a)) :
    (∀ t : ℕ, Robust.robustValue M t = Robust.robustValue M' t) ∧
    (∀ (u : Robust.Control n m N) (t : ℕ), Robust.policyValue M u t = Robust.policyValue M' u t) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
