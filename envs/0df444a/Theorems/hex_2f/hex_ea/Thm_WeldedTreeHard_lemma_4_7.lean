-- Prove2me | Theorems.hex_2f.hex_ea.Thm_WeldedTreeHard_lemma_4_7
-- name    : WeldedTreeHard.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:54.143296+00:00
-- url     : https://prove2.me/theorems/2fea257d-4ffe-5852-9850-e22711347565
-- title:
--   Lemma 4.7 — along a basis history each step adds at most one logical edge e with |e ∩ V̂(I_{t−1})| ≤ 1, and Ĝ(I_t) is a forest
-- statement:
--   For even $n\ge16$, a welded tree with a proper coloring, a $q$-query algorithm ($q\ge1$) with $\widetilde{cpWT}$ and its $T=8q+1$ steps, and every basis history $h=((a_t,I_t))_{t\in[0,T]}$: $\hat G(I_t)$ is a forest for every $t\in[0,T]$, and for every $t\in[T]$, if $A_r=\hat E(I_t)\setminus\hat E(I_{t-1})\ne\emptyset$ then $A_r=\{e\}$ with $|e\cap\hat V(I_{t-1})|\le1$.
--
--   Differences from the source:
--   - generalization: "If A_r ≠ ∅, then … Ĝ(I_t) is a forest" (forest only when A_r ≠ ∅) → Ĝ(I_t) is a forest for every t ∈ [0, T]; reason: the proof is an induction proving the forest property at every step; the paper's conclusion is the case A_r ≠ ∅
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.7, p. 26

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.7** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.7, p. 26). Fix some `t ∈ [T]` and let
`A_r = Ê(I_t) \ Ê(I_{t−1})`. If `A_r ≠ ∅`, then `A_r = {e}` such that `|e ∩ V̂(I_{t−1})| ≤ 1` and `Ĝ(I_t)` is a
forest.

**Formalization Note.** For any basis history `h` (Definition 4.6) of a `q`-query algorithm (`q ≥ 1`) with
`c̃pWT` and its step decomposition, `T = 8q + 1`. The forest property is stated for every `t ∈ [0, T]`
(the proof's induction gives it unconditionally). `n ≥ 16` even, `l = n/2`. -/
theorem lemma_4_7 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (h : ℕ → (QReg n × W) × Db (n / 2) G)
    (hh : IsBasisHistory (n / 2) G A h) :
    (∀ t, t ≤ numSteps q → (logGraph (h t).2).IsAcyclic) ∧
      ∀ t, 1 ≤ t → t ≤ numSteps q → logEdges (h t).2 \ logEdges (h (t - 1)).2 ≠ ∅ →
        ∃ e : Sym2 ℕ, logEdges (h t).2 \ logEdges (h (t - 1)).2 = {e} ∧
          ((logVerts (h (t - 1)).2).filter fun u => u ∈ e).card ≤ 1 := by sorry

end WeldedTreeHard
