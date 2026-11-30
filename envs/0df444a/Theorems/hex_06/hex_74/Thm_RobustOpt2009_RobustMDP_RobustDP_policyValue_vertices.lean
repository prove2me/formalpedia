-- Prove2me | Theorems.hex_06.hex_74.Thm_RobustOpt2009_RobustMDP_RobustDP_policyValue_vertices
-- name    : RobustOpt2009.RobustMDP.RobustDP.policyValue_vertices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:45:02.998796+00:00
-- url     : https://prove2.me/theorems/06742333-90aa-5e88-96b0-c272adeb2b11
-- title:
--   Worst-case strategy evaluation (13.3.4) over polytopes = finite vertex max
-- statement:
--   For polytopic uncertainty sets, the worst-case evaluation (13.3.4) of a fixed strategy only needs a finite maximum over the vertices.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, $m$ actions and horizon $N$. Fix a control strategy $u=(u_0,\dots,u_{N-1})$. Suppose every uncertainty set is the convex hull of a finite nonempty set of transition rows, $\mathcal P_t(i,a)=\operatorname{conv}F_t(i,a)$. Then the worst-case value function $v^u$ of the strategy, defined by the backward recursion (13.3.4), satisfies
--
--   $$
--   v^u_t(i)=c_t(i,u_t(i))+\max_{p\in F_t(i,u_t(i))}\sum_j p_j\,v^u_{t+1}(j),\qquad t<N .
--   $$
--
--   So evaluating the effect of uncertainty on a given strategy requires, at each stage and state, only finitely many inner products with the vertices of the corresponding polytope. This complements the tractability discussion of Section 13.3.1, which treats the optimal recursion (13.3.1).
--
--   **Formalization Note.** The vertex sets are `Finset`s, and the finite maximum is `Finset.sup'`. The recursion (13.3.4) is `Robust.policyValue`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursion (13.3.4), p. 350, and Section 13.3.1 'Tractability Issues', p. 351 (convex-hull remark). https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policyValue_vertices {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N)
    (F : Fin N → Fin n → Fin m → Finset (Fin n → ℝ)) (hF : ∀ t i a, (F t i a).Nonempty)
    (hrows : ∀ t i a, M.rows t i a = convexHull ℝ (↑(F t i a) : Set (Fin n → ℝ)))
    (t : ℕ) (h : t < N) (i : Fin n) :
    Robust.policyValue M u t i =
      M.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) +
        (F ⟨t, h⟩ i (u ⟨t, h⟩ i)).sup' (hF ⟨t, h⟩ i (u ⟨t, h⟩ i))
          (fun p => ∑ j, p j * Robust.policyValue M u (t + 1) j) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
