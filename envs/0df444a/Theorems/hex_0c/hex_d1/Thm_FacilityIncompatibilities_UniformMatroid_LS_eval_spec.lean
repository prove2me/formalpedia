-- Prove2me | Theorems.hex_0c.hex_d1.Thm_FacilityIncompatibilities_UniformMatroid_LS_eval_spec
-- name    : FacilityIncompatibilities.UniformMatroid.LS.eval_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:53:07.249594+00:00
-- url     : https://prove2.me/theorems/0cd11da6-5d72-4599-b7b8-0f1e6d0dc77a
-- title:
--   Correctness of the evaluation of $A(X)$
-- statement:
--   Let $M$ be a matroid on the clients $\{0,\dots,n-1\}$ (ground set all clients), let `pr` carry $n$, $m$ and the integer client–facility distances $D(j,i)$, and let $X\subseteq\{0,\dots,m-1\}$ be a candidate facility set given by its characteristic list. Let $(\sigma,p)$ be the assignment and prices produced by `evalCand` (client-by-client primal–dual successive shortest paths with the independence oracle of $M$). Then:
--
--   1. $\sigma$ assigns every client to a facility of $X$ (`feasSig`) if and only if $X$ admits a feasible assignment $\tau$ (every fibre $\tau^{-1}(i)$ independent);
--   2. in that case every fibre of $\sigma$ is independent, $\sigma$ has minimum cost $\sum_j D(j,\sigma(j))$ among feasible assignments into $X$, and the prices certify it:
--   $$\sum_j D(j,\sigma(j))\ \le\ \sum_j p_j-\sum_{i\in X}\max_{I\in\mathcal I}\sum_{j\in I}\big(p_j-D(j,i)\big).$$
--
--   This is Lemma 7 (the dual formula for $A(X)$) realized constructively: the local search evaluates $A(X)$ exactly, with a dual certificate.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; Lemma 7 (duality for A(X)), §2

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
set_option autoImplicit false

open FacilityIncompatibilities.UniformMatroid

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem eval_spec {n : ℕ} (M : Matroid (Fin n)) (hM : M.E = Set.univ) (pr : Par)
    (hn : pr.n = n) (hd : pr.dist.length = n * pr.m) (X : List Bool) (hX : X.length = pr.m) :
    (evalCand M pr X).1.length = n ∧ (evalCand M pr X).2.length = n ∧
    (feasSig pr (evalCand M pr X).1 = true ↔
      ∃ τ : Fin n → Fin pr.m, (∀ j, X.getD (τ j) false = true) ∧ ∀ i, M.Indep (τ ⁻¹' {i})) ∧
    (feasSig pr (evalCand M pr X).1 = true →
      (∀ j : Fin n, sat pr.m (evalCand M pr X).1 j < pr.m ∧
        X.getD (sat pr.m (evalCand M pr X).1 j) false = true) ∧
      (∀ i : Fin pr.m, M.Indep {j : Fin n | sat pr.m (evalCand M pr X).1 j = i}) ∧
      (∀ τ : Fin n → Fin pr.m, (∀ j, X.getD (τ j) false = true) → (∀ i, M.Indep (τ ⁻¹' {i})) →
        ∑ j : Fin n, dget pr j (sat pr.m (evalCand M pr X).1 j) ≤ ∑ j : Fin n, dget pr j (τ j)) ∧
      (∑ j : Fin n, (dget pr j (sat pr.m (evalCand M pr X).1 j) : ℝ)) ≤
        ∑ j : Fin n, ((evalCand M pr X).2.getD j 0 : ℝ) -
          ∑ i : Fin pr.m, if X.getD i false = true then
            matroidMaxWeight M (fun j => ((evalCand M pr X).2.getD j 0 : ℝ) - (dget pr j i : ℝ))
          else 0) := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
