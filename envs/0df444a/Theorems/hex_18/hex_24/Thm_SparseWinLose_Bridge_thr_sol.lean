-- Prove2me | Theorems.hex_18.hex_24.Thm_SparseWinLose_Bridge_thr_sol
-- name    : SparseWinLose.Bridge.thr_sol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:58:37.850842+00:00
-- url     : https://prove2.me/theorems/18244d11-9bf0-5594-a2ff-9fb7f148f873
-- title:
--   WSNE of the threshold-graph game gives a threshold solution
-- statement:
--   Let $H$ be a directed graph on $\{0,\dots,n_0-1\}$ (self-loops allowed) and let $\mathcal P(H)$ be its polymatrix game ([definition](p2m:definition/7c2b04f4-c2d9-5e48-b792-5ca54a2f2a49)). Let $\kappa,\delta$ be reals with
--   $$
--   0\le\kappa,\qquad 0\le\delta<2\kappa,\qquad \delta<\tfrac15 ,
--   $$
--   and let $\sigma$ be a $\delta$-well-supported Nash equilibrium of $\mathcal P(H)$. For every vertex $v$ let $z_v=\sigma_v(1)$ be the probability with which the right ("value") player of $v$ plays action $1$. Then $z$ is a $\kappa$-threshold solution of $H$: $z_v\in[0,1]$ for every $v$, and
--   $$
--   \sum_{u\to v} z_u>\tfrac12+\kappa\ \Longrightarrow\ z_v\le\kappa,\qquad \sum_{u\to v} z_u<\tfrac12-\kappa\ \Longrightarrow\ z_v\ge1-\kappa .
--   $$
--
--   In particular, with $\kappa=1/12$ and $\delta=1/10$, an approximate equilibrium of the restricted polymatrix game yields a solution of the threshold game, which is PPAD-hard to find (Panageas–Shein–Taherijam–Vazirani, Definition 2.1 and §2.1). This is the correctness half of a reduction from threshold games to the $\delta$-RePolymatrix problem of Definition 5.1, used in place of Appendix A for the fixed approximation $\delta=1/10$.
--
--   **Formalization Note** The threshold graph is `⟨n0, adj⟩ : HZTractability.ThrGraph` and the value of vertex `v` is `σ (Sum.inr (Fin.castAdd n0 v)) 1`.
-- source:
--   New bridge lemma for the mission 'The Complexity of Sparse Win-Lose Bimatrix Games' (arXiv:2602.18380v2, Definition 5.1, pp. 10-11, and the hypotheses of Lemmas 2-4, pp. 12-14); threshold games: Panageas-Shein-Taherijam-Vazirani, arXiv:2610.35848, Definition 2.1, p. 6.

import Mathlib
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_7c.hex_2b.Def_SparseWinLose_ThrBridge
import Definitions.hex_7c.hex_6f.Def_HZTractability_IsThresholdSol

set_option autoImplicit false

namespace SparseWinLose.Bridge
theorem thr_sol (n0 : ℕ) (adj : Fin n0 → Fin n0 → Bool)
    (σ : Fin (n0 + n0) ⊕ Fin (n0 + n0) → Fin 2 → ℝ) (κ δ : ℝ) (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ)
    (hδκ : δ < 2 * κ) (hδ : δ < 1 / 5) (hσ : IsPolyWSNE δ (thrPoly n0 adj) σ) :
    HZTractability.IsThresholdSol κ ⟨n0, adj⟩ (fun v => σ (Sum.inr (Fin.castAdd n0 v)) 1) := by sorry
end SparseWinLose.Bridge
