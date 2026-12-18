-- Prove2me | Theorems.hex_09.hex_ea.Thm_CumulantFermion_proposition_1
-- name    : CumulantFermion.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:42.795388+00:00
-- url     : https://prove2.me/theorems/09ea67da-5680-526f-829e-c77e7cf31121
-- title:
--   Proposition 1 — $\int_{[0,1]^{n-1}}p_{T,\omega}=1/(b_1\cdots b_{n-1})$ (60) and $\sum_{\omega\in\mathcal S(T)}\int p_{T,\omega}=1$ (61)
-- statement:
--   For a tree $T$ on $n\ge1$ vertices and a growing path $\omega$ of $T$, with $b_i$ the number of edges of $T$ crossing $X_i=\{\omega(1),\dots,\omega(i)\}$: (60) $\int_{[0,1]^{n-1}}p_{T,\omega}(t)\,dt=1/(b_1\cdots b_{n-1})$, and (61) $\sum_{\omega'\in\mathcal S(T)}\int_{[0,1]^{n-1}}p_{T,\omega'}(t)\,dt=1$.
--
--   Differences from the source:
--   - encoding: a tree on a vertex set N ⊂ [s], |N| = n, rooted at min N → a tree on Fin n rooted at 0; reason: the order-preserving relabelling N ≃ Fin n maps trees, growing paths and the b_i to each other
--   - encoding: a growing path ω = (ω(1), …, ω(n)) with ω(1) = min N and each parent earlier → a permutation ω of Fin n with ω 0 = 0 and every later vertex adjacent to an earlier one; reason: for a tree, adjacency to an earlier vertex is equivalent to the parent appearing earlier
--   - encoding: t = (t_1, …, t_{n−1}) → t : Fin (n−1) → ℝ, t q = t_{q+1}; reason: index shift
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Proposition 1, p. 39

import Definitions.hex_41.hex_53.Def_CumulantFermion_Tree

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

open Classical in
/-- **Proposition 1.** For a tree `T` on `n ≥ 1` vertices (relabelled `Fin n`, root `0` = the minimum)
and a growing path `ω` of `T`, with `b_i` the number of edges crossing `X_i = {ω(1), …, ω(i)}`:
(60) `∫_{[0,1]^{n−1}} p_{T,ω}(t) dt = 1/(b_1⋯b_{n−1})`, and (61) `Σ_{ω' ∈ 𝒮(T)} ∫_{[0,1]^{n−1}} p_{T,ω'}(t) dt = 1`
(arXiv:2512.12010v2, Proposition 1, p. 39). -/
theorem proposition_1 (n : ℕ) (hn : 1 ≤ n) (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (ω : Equiv.Perm (Fin n)) (hω : IsGrowingPath T ω) :
    (∫ t in Set.Icc (0 : Fin (n - 1) → ℝ) 1, pTw T ω t) =
        1 / ∏ q : Fin (n - 1), (bcount T ω (q.val + 1) : ℝ) ∧
      ∑ ω' ∈ Finset.univ.filter (fun ω' : Equiv.Perm (Fin n) => IsGrowingPath T ω'),
        (∫ t in Set.Icc (0 : Fin (n - 1) → ℝ) 1, pTw T ω' t) = 1 := by sorry

end CumulantFermion
