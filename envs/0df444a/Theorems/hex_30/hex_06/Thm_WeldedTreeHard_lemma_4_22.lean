-- Prove2me | Theorems.hex_30.hex_06.Thm_WeldedTreeHard_lemma_4_22
-- name    : WeldedTreeHard.lemma_4_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:49.776205+00:00
-- url     : https://prove2.me/theorems/3006caf3-99aa-5f57-9780-c03046b092ee
-- title:
--   Lemma 4.22 — estimate for types (i)-(iii): ‖Vζ_b − ζ′_b‖² ≤ 16δ(|c⊥|² + Σ|c_z|²) ≤ 32δ‖ζ_b‖²
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every assignment group $b\in B_{V,a,j}$ of type (i), (ii) or (iii) ($j\in[0,T]$) and all coefficients $c_\perp$, $(c_z)_{z\in\mathcal Z}$ with $c'$ as in (89) and $\zeta_b,\zeta'_b$ as in (90): $\|V\zeta_b-\zeta'_b\|^2\le16\delta(|c_\perp|^2+\sum_{z\in\mathcal Z}|c_z|^2)\le32\delta\|\zeta_b\|^2$ (92).
--
--   Differences from the source:
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.22 (Estimate for types (i)-(iii)), p. 38

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.22** (Estimate for types (i)–(iii); Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.22, p. 38). Fix
some type in {(i), (ii), (iii)} and `b ∈ B_{V,a,j}` of this type. For any choice of coefficients in (89) and
corresponding vectors in (90), `‖V ζ_b − ζ'_b‖² ≤ 16δ (|c_⊥|² + Σ_{z ∈ 𝒵} |c_z|²) ≤ 32δ ‖ζ_b‖²` (92).

**Formalization Note.** `j ∈ [0, T]`, any algorithm basis state `a`; `V` acts with the identity on the
workspace. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem lemma_4_22 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (a : QReg n × W) (V : Prim) (j : ℕ) (hj : j ≤ (numSteps q))
    (g : AGroup (n / 2) G) (hg : IsGroup (n / 2) G ρ σ (numSteps q) V a j g) (hI : g.IsTypeI_III)
    (c₀ : ℂ) (c : AVal → ℂ) :
    ‖primOpA (n / 2) G W V (zeta (n / 2) G ρ σ a g c₀ c) - zetaP (n / 2) G ρ σ a g c₀ c‖ ^ 2 ≤
        16 * deltaT n (numSteps q) * (‖c₀‖ ^ 2 + ∑ z ∈ g.Zset (n / 2) G ρ σ a, ‖c z‖ ^ 2) ∧
      16 * deltaT n (numSteps q) * (‖c₀‖ ^ 2 + ∑ z ∈ g.Zset (n / 2) G ρ σ a, ‖c z‖ ^ 2) ≤
        32 * deltaT n (numSteps q) * ‖zeta (n / 2) G ρ σ a g c₀ c‖ ^ 2 := by sorry

end WeldedTreeHard
