-- Prove2me | Theorems.hex_19.hex_a3.Thm_WeldedTreeHard_proposition_4_19
-- name    : WeldedTreeHard.proposition_4_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:53.308888+00:00
-- url     : https://prove2.me/theorems/19a3b725-ec4a-5dfb-a77d-1e08fc429bfb
-- title:
--   Proposition 4.19 — available assignments for types (i)-(iii): the values of m_ϕ and |𝒵 ∖ 𝒵_ϕ|, and |a⟩|g_{D_z}⟩ = Σ √µ_H(ϕ)|ξ_z(ϕ)⟩
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every algorithm basis state $a$, $j\in[0,T]$ and assignment group $b\in B_{V,a,j}$ with base $D_\perp=(H,P,C^{out})$, and every $\phi$ with $G_{D_\perp}(\phi)=1$: type (i) $m_\phi=M+1-|P|$, $|\mathcal Z\setminus\mathcal Z_\phi|=|H|-1$; type (ii) $m_\phi=M+1-|P|$, $|\mathcal Z\setminus\mathcal Z_\phi|=0$; type (iii) $m_\phi\ge|E_b|-|L_\phi|-6|C_\phi|$, $|\mathcal Z\setminus\mathcal Z_\phi|\le6|D_\perp|$ (81). For types (i)-(iii) and every $z\in\mathcal Z$: $|a\rangle|g_{D_z}\rangle=\sum_{\phi:G_{D_z}(\phi)=1}\sqrt{\mu_H(\phi)}|\xi_z(\phi)\rangle$ (82).
--
--   Differences from the source:
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Proposition 4.19 (Available assignments for types (i)-(iii)), p. 36

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance
open Classical

namespace WeldedTreeHard

/-- **Proposition 4.19** (Available assignments for types (i)–(iii); Miloschewsky–Podder, arXiv:2609.20651v1,
Proposition 4.19, p. 36). Fix some type in {(i), (ii), (iii)} and an assignment group `b ∈ B_{V,a,j}` of
this type. For every `ϕ` with `G_{D_⊥}(ϕ) = 1`, (81): type (i): `m_ϕ = M + 1 − |P|`, `|𝒵 \ 𝒵_ϕ| = |H| − 1`;
type (ii): `m_ϕ = M + 1 − |P|`, `|𝒵 \ 𝒵_ϕ| = 0`; type (iii): `m_ϕ ≥ |E_b| − |L_ϕ| − 6|C_ϕ|`,
`|𝒵 \ 𝒵_ϕ| ≤ 6|D_⊥|`. Furthermore, `|a⟩_A |g_{D_z}⟩ = Σ_{ϕ : G_{D_z}(ϕ) = 1} √µ_H(ϕ) |ξ_z(ϕ)⟩` (`z ∈ 𝒵`) (82).

**Formalization Note.** `j ∈ [0, T]`, any algorithm basis state `a` (any finite workspace); in type (iii)
`b` is the class of the queried edge `h = e_β(u)`, `l = P(u, o)`; the inequality is in `ℤ`. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem proposition_4_19 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (a : QReg n × W) (j : ℕ) (hj : j ≤ (numSteps q)) :
    (∀ D : Desc (n / 2) G, IsGroup (n / 2) G ρ σ (numSteps q) .invLab a j (.inv D) →
      ∀ ϕ, Good (n / 2) G ρ σ D ϕ →
        (AGroup.inv D).mphi (n / 2) G ρ σ a ϕ = labelBound n + 1 - D.P.card ∧
        ((AGroup.inv D).Zset (n / 2) G ρ σ a \ (AGroup.inv D).Zphi (n / 2) G ρ σ a ϕ).card =
          D.H.card - 1) ∧
    (∀ (D : Desc (n / 2) G) (w : PLoc), IsGroup (n / 2) G ρ σ (numSteps q) .forLab a j (.forw D w) →
      ∀ ϕ, Good (n / 2) G ρ σ D ϕ →
        (AGroup.forw D w).mphi (n / 2) G ρ σ a ϕ = labelBound n + 1 - D.P.card ∧
        ((AGroup.forw D w).Zset (n / 2) G ρ σ a \
          (AGroup.forw D w).Zphi (n / 2) G ρ σ a ϕ).card = 0) ∧
    (∀ D : Desc (n / 2) G, IsGroup (n / 2) G ρ σ (numSteps q) .edge a j (.outE D) →
      ∀ ϕ, Good (n / 2) G ρ σ D ϕ →
      ∀ (u : ℕ) (b : PClass n (n / 2)) (h : ↥(G.classEdges (n / 2) b.1)) (dir : Bool),
        D.outSrc (qLab a) = some u → permData (n / 2) G u (qCol a) = some ⟨b, h, dir⟩ →
        ((AGroup.outE D).mphi (n / 2) G ρ σ a ϕ : ℤ) ≥
            (classSize (n / 2) G b : ℤ) - (Iphi D ρ ϕ).1.size - 6 * edgeSize (Iphi D ρ ϕ).2 ∧
        ((AGroup.outE D).Zset (n / 2) G ρ σ a \ (AGroup.outE D).Zphi (n / 2) G ρ σ a ϕ).card ≤
          6 * D.size) ∧
    (∀ (V : Prim) (g : AGroup (n / 2) G), IsGroup (n / 2) G ρ σ (numSteps q) V a j g → g.IsTypeI_III →
      ∀ z ∈ g.Zset (n / 2) G ρ σ a,
        ketTensor (WeldedPath.ket a) (gVec (n / 2) G ρ σ (g.ext (n / 2) G a z)) =
          ∑ ϕ : PhiH n g.base.H,
            if Good (n / 2) G ρ σ (g.ext (n / 2) G a z) (toTotal ϕ) then
              ((Real.sqrt (muH (n / 2) G ρ σ g.base.H (toTotal ϕ)) : ℝ) : ℂ) •
                g.xi (n / 2) G ρ a (toTotal ϕ) (some z)
            else 0) := by sorry

end WeldedTreeHard
