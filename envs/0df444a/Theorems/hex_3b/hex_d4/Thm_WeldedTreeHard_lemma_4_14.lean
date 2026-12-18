-- Prove2me | Theorems.hex_3b.hex_d4.Thm_WeldedTreeHard_lemma_4_14
-- name    : WeldedTreeHard.lemma_4_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:34.52968+00:00
-- url     : https://prove2.me/theorems/3bd42d74-6f80-5d76-a136-c2d1553a25af
-- title:
--   Lemma 4.14 — if every fixed-weld escape is at most Γ, then ‖Π_R|ψ_T⟩‖² ≤ 8T²Γ
-- statement:
--   For even $n\ge16$, a welded tree with a proper coloring and a $q$-query algorithm ($q\ge1$) with $\widetilde{cpWT}$ and $T=8q+1$ steps: if $\Gamma\ge0$ satisfies $\|\Pi^{bdry}_{\rho,\sigma}W_{\rho,t}A^\sigma_{\rho,t}|\psi_{t-1}\rangle\|^2\le\Gamma\|A^\sigma_{\rho,t}|\psi_{t-1}\rangle\|^2$ for all weld records $\rho$, steps $t\in[T]$ and directions $\sigma$ (60), then $\|\Pi_R|\psi_T\rangle\|^2\le8T^2\Gamma$.
--
--   Differences from the source:
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: σ ∈ {→, ←} → σ : Bool (true = →); reason: a relabeling
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.14, p. 29

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.14** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.14, p. 29). Suppose that there exists some
`Γ ≥ 0` such that for all `ρ, t, σ`,
`‖Π^{bdry}_{ρ,σ} W_{ρ,t} A^σ_{ρ,t} |ψ_{t−1}⟩‖² ≤ Γ ‖A^σ_{ρ,t} |ψ_{t−1}⟩‖²` (60). Then `‖Π_R |ψ_T⟩‖² ≤ 8T²Γ`.

**Formalization Note.** For any `q`-query algorithm (`q ≥ 1`) with `c̃pWT` and its step decomposition,
`T = 8q + 1`, `|ψ_t⟩ = V_t ⋯ V_1 |0⟩_A |⊥⟩_I`; `ρ` ranges over the weld records, `t` over `[T]`; `Π_R` as in
(34); `n ≥ 16` even, `l = n/2`. -/
theorem lemma_4_14 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (h60 : ∀ ρ ∈ weldRecords (n / 2) G, ∀ t, 1 ≤ t → t ≤ numSteps q → ∀ σ : Bool,
      ‖projBdry (n / 2) G W ρ σ
          (Wret (n / 2) G A ρ t (Adir (n / 2) G A ρ σ t (psiStep (n / 2) G A (t - 1))))‖ ^ 2 ≤
        Γ * ‖Adir (n / 2) G A ρ σ t (psiStep (n / 2) G A (t - 1))‖ ^ 2) :
    ‖projR (n / 2) G W (psiStep (n / 2) G A (numSteps q))‖ ^ 2 ≤
      8 * (numSteps q : ℝ) ^ 2 * Γ := by sorry

end WeldedTreeHard
