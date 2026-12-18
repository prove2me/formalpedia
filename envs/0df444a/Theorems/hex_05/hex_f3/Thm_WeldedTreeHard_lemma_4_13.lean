-- Prove2me | Theorems.hex_05.hex_f3.Thm_WeldedTreeHard_lemma_4_13
-- name    : WeldedTreeHard.lemma_4_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:56.559855+00:00
-- url     : https://prove2.me/theorems/05f3268f-a5d3-5572-889b-856ab9df4a43
-- title:
--   Lemma 4.13 — Σ_ρ Σ_σ ‖A^σ_{ρ,t}|ψ⟩‖² ≤ 4‖|ψ⟩‖²
-- statement:
--   For even $n\ge16$, a welded tree with a proper coloring, a $q$-query algorithm ($q\ge1$) with $\widetilde{cpWT}$, every $t\in[T]$ and every vector $|\psi\rangle$: $\sum_\rho\sum_{\sigma\in\{\to,\leftarrow\}}\|A^\sigma_{\rho,t}|\psi\rangle\|^2\le4\||\psi\rangle\|^2$ (sum over all weld records).
--
--   Differences from the source:
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: σ ∈ {→, ←} → σ : Bool (true = →); reason: a relabeling
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.13, p. 29

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.13** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.13, p. 29). For any `t ∈ [T]` and vector
`|ψ⟩`, `Σ_ρ Σ_{σ ∈ {→,←}} ‖A^σ_{ρ,t} |ψ⟩‖² ≤ 4 ‖|ψ⟩‖²` (58).

**Formalization Note.** `ρ` ranges over all weld records; for any `q`-query algorithm (`q ≥ 1`) with `c̃pWT`,
`T = 8q + 1`; `n ≥ 16` even, `l = n/2`. -/
theorem lemma_4_13 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ numSteps q)
    (ψ : Hil ((QReg n × W) × Db (n / 2) G)) :
    ∑ ρ ∈ weldRecords (n / 2) G, ∑ σ : Bool, ‖Adir (n / 2) G A ρ σ t ψ‖ ^ 2 ≤ 4 * ‖ψ‖ ^ 2 := by sorry

end WeldedTreeHard
