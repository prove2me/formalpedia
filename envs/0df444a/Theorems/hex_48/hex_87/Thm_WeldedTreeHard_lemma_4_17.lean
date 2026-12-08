-- Prove2me | Theorems.hex_48.hex_87.Thm_WeldedTreeHard_lemma_4_17
-- name    : WeldedTreeHard.lemma_4_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:12.219241+00:00
-- url     : https://prove2.me/theorems/4887f581-7284-5c71-8cdb-9cb328959faa
-- title:
--   Lemma 4.17 — I_ϕ is a valid injective database with a forest logical graph, (D, ϕ) ↦ I_ϕ is injective, sizes add up, and K_{ρ,σ}(I_ϕ) is the tree of H
-- statement:
--   Standing assumptions of Section 4.3 (p. 30): $n\ge16$ even, a welded tree with a proper coloring, a weld record $\rho$, a direction $\sigma$, $T=8q+1$ ($q\ge1$) and Eq. (61) $2^{14}(T+1)^4/\sqrt N<1$.
--   For every $D=(H,P,C^{out})\in\mathcal D$ and good $\phi$ ($G_D(\phi)=1$): the label records $\{(j_\phi(x),P(x))\}$ and the edge records $C^{out}\cup\{\rho\}\cup\{\theta_{\tau\beta}(\phi)\}$ are partial injections and are exactly the records of $I_\phi=(L_\phi,C_\phi)$; $\hat G(I_\phi)$ is a forest; $I_\phi$ determines $D$ and $\phi|_H$ among good pairs; $|L_\phi|+|C_\phi|+1=|P|+|C^{out}|+|H|$; and $K_{\rho,\sigma}(I_\phi)=(\phi(H),\{\{\phi(\tau),\phi(\tau\beta)\}:\tau\beta\in H\})$.
--
--   Differences from the source:
--   - reading: "{{ϕ(τ), ϕ(τβ) : τβ ∈ H}}" (misplaced brace) → {{ϕ(τ), ϕ(τβ)} : τβ ∈ H}; reason: the proof (p. 33) writes {{ϕ(τ), ϕ(τβ)} : τβ ∈ H}
--   - reading: "I_ϕ is a valid injective database" → the record sets (68), (69) are partial injections and I_ϕ has exactly these records; reason: the content of the proof (p. 33)
--   - reading: "the mapping itself is injective" → I_ϕ = I_{ϕ′} for good pairs (D, ϕ), (D′, ϕ′) in 𝒟 implies D = D′ and ϕ = ϕ′ on H; reason: p. 34: "fixing (D, ϕ) is the same as fixing the database I"
--   - reading: C^out "forms a valid instance which can be created using c̃pWT" (p. 32) → the logical graph of C^out ∪ {ρ} is a forest (in ValidDesc); reason: the only property the proofs use (proof of Lemma 4.17, p. 33, via Lemma 4.7); "can be created" is not otherwise defined
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: color sequences τβ, maps ϕ : H → V_n ∪ {⊥}, locations of 𝒫 = (([0,M]∖{r})×{o}) ∪ (H×{i}) → lists with τβ = τ ++ [β]; ϕ as a map ↥H → Option (Fin |V_n|) used through a total function (⊥ off H); locations Sum.inl u / Sum.inr τ; P as its set of pairs; reason: a change of representation; same objects
--   - encoding: σ ∈ {→, ←} → σ : Bool (true = →); reason: a relabeling
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.17, p. 33

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.17** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.17, p. 33). For any instance
`(D, ϕ) → I_ϕ` mapped as described above, `I_ϕ` is a valid injective database, its logical graph it
represents is a forest, the mapping itself is injective and we have that
`|L_ϕ| + |C_ϕ| + 1 = |P| + |C^out| + |H|`, `K_{ρ,σ}(I_ϕ) = (ϕ(H), {{ϕ(τ), ϕ(τβ)} : τβ ∈ H})`.

**Formalization Note.** For `D ∈ 𝒟` and a good map `ϕ` (`G_D(ϕ) = 1`). "Valid injective database": the
label records `(68)` and the edge records `(69)` are partial injections and `I_ϕ` has exactly these
records. "Injective": `I_ϕ` determines `D` and `ϕ` on `H` among good pairs. `K_{ρ,σ}` is given by its vertex
and edge sets; the edge set is read `{{ϕ(τ), ϕ(τβ)} : τβ ∈ H}` (the printed brace is misplaced; proof,
p. 33). Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem lemma_4_17 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (D : Desc (n / 2) G) (hD : ValidDesc (n / 2) G ρ σ (numSteps q) D)
    (ϕ : List (Fin 3) → Option ℕ) (hϕ : Good (n / 2) G ρ σ D ϕ) :
    IsPartialInj (Lpairs D ϕ) ∧ labRecs (Iphi D ρ ϕ).1 = Lpairs D ϕ ∧
    IsPartialInj (Cpairs D ρ ϕ) ∧ recs (Iphi D ρ ϕ).2 = Cpairs D ρ ϕ ∧
    (logGraph (Iphi D ρ ϕ)).IsAcyclic ∧
    (∀ (D' : Desc (n / 2) G) (ϕ' : List (Fin 3) → Option ℕ),
      ValidDesc (n / 2) G ρ σ (numSteps q) D' → Good (n / 2) G ρ σ D' ϕ' →
      Iphi D' ρ ϕ' = Iphi D ρ ϕ → D' = D ∧ ∀ τ ∈ D.H, ϕ' τ = ϕ τ) ∧
    (Iphi D ρ ϕ).1.size + edgeSize (Iphi D ρ ϕ).2 + 1 = D.P.card + edgeSize D.Cout + D.H.card ∧
    compVerts (Iphi D ρ ϕ) ρ σ = imgH D.H ϕ ∧ compEdges (Iphi D ρ ϕ) ρ σ = treeEdgesH D.H ϕ := by sorry

end WeldedTreeHard
