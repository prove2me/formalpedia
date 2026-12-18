-- Prove2me | Theorems.hex_39.hex_4d.Thm_WeldedTreeHard_lemma_4_24
-- name    : WeldedTreeHard.lemma_4_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:10.01932+00:00
-- url     : https://prove2.me/theorems/394d7aa4-9deb-54a1-a16f-4d1ef009c3a3
-- title:
--   Lemma 4.24 — querying the weld ρ: ‖(Π_ρ p̃C_edg Π_ρ − 1)ζ‖ ≤ 8‖ζ‖/√N
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every vector $\zeta=\sum_{a,I}c_{a,I}|a,I\rangle$ with $\Pi_\rho\zeta=\zeta$ whose support consists of basis states with $|L|+|C|\le T+1$ and a query $(l,\alpha)$ ($\alpha$ the color of $\rho=(\alpha,e,f)$) with $L^{-1}(l)\in\{tail(e),head(f)\}$: $\|(\Pi_\rho\widetilde{pC}_{edg}\Pi_\rho-1)\zeta\|\le8\|\zeta\|/\sqrt N$.
--
--   Differences from the source:
--   - reading: "|L| + |C| ≤ T + 1 and a represents the query (l, α) where L^{-1}(l) ∈ {tail(e), head(f)}" → both conditions on every basis state of the support of ζ; reason: conditions on the vector ζ = Σ c_{a,I}|a, I⟩
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.24 (Querying the weld ρ), p. 41

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.24** (Querying the weld `ρ`; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.24, p. 41). For any
`ρ = (α, e, f)`, let `ζ = Σ_{a,I} c_{a,I} |a, I⟩_{AI}` be a vector such that `Π_ρ ζ = ζ`, `|L| + |C| ≤ T + 1` and
`a` represents the query `(l, α)` where `L^{-1}(l) ∈ {tail(e), head(f)}`. Then
`‖(Π_ρ p̃C_edg Π_ρ − 1)ζ‖ ≤ 8‖ζ‖/√N`.

**Formalization Note.** The size and query conditions hold on the support of `ζ` (every basis state
`|a, L, C⟩` with `c_{a,L,C} ≠ 0`); any finite workspace. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem lemma_4_24 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (ζ : Hil ((QReg n × W) × Db (n / 2) G))
    (hρζ : projRho (n / 2) G W ρ ζ = ζ)
    (hsupp : ∀ p, ζ p ≠ 0 → p.2.1.size + edgeSize p.2.2 ≤ (numSteps q) + 1 ∧ qCol p.1 = ρ.1 ∧
      (invL p.2.1 (qLab p.1) = some ρ.2.1.tail ∨ invL p.2.1 (qLab p.1) = some (ρ.2.2.head n))) :
    ‖((projRho (n / 2) G W ρ).comp ((liftOracle (pCedgFresh (n / 2) G)).comp
        (projRho (n / 2) G W ρ)) - 1) ζ‖ ≤ 8 * ‖ζ‖ / Real.sqrt (2 ^ n) := by sorry

end WeldedTreeHard
