-- Prove2me | Theorems.hex_0f.hex_6e.Thm_InterdepComplexity_section_3_1_binary_matching
-- name    : InterdepComplexity.section_3_1_binary_matching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:45:56.251506+00:00
-- url     : https://prove2.me/theorems/0f6e86f8-993d-5552-afa8-0921b7288734
-- title:
--   Section 3.1: for $k=2$, $\mathrm{Det}_\gamma$ is a bipartite matching covering the must-match profiles
-- statement:
--   This is the reduction of $\mathrm{Det}_\gamma$ to bipartite matching for binary signals (Section 3.1; it is also the first step of the proof of Theorem 2).
--
--   Let $n$ agents have binary signals, so profiles are $s\in[2]^n$. Let $\rho_i(s)>0$ be performance ratios and let every $\sigma_i(s_{-i})$ be a strict order on $[2]$ (irreflexive and asymmetric). Fix $\gamma>0$. At each profile $s$ define
--
--   1. the **acceptable** agents $A_\gamma(s)=\{i : \rho_i(s)\ge 1/\gamma\}$;
--   2. the **constrained** agents $C(s)=\{i : (s_i,s'_i)\in\sigma_i(s_{-i})\text{ for some } s'_i\}$.
--
--   A profile is **must-match** when $A_\gamma(s)\subseteq C(s)$, and **may-match** otherwise; $M_\gamma$ is the set of must-match profiles. For $i\in[n]$, write $\bar s^{(i)}=(\bar s_i,s_{-i})$ for the profile obtained by flipping the signal of agent $i$. The graph $G_\gamma$ has an edge from $s$ to $\bar s^{(i)}$ when
--
--   $$
--   (s_i,\bar s_i)\in\sigma_i(s_{-i}),\qquad i\in A_\gamma(s)\cap A_\gamma(\bar s^{(i)}),\qquad s\in M_\gamma .
--   $$
--
--   **Statement.** There is a deterministic truthful mechanism $x\in TD(\sigma)$ with $R(\rho,x)\le\gamma$ if and only if $G_\gamma$ has a matching covering every must-match profile. Equivalently, there is a choice of an edge $s\to\bar s^{(\mu(s))}$ at every $s\in M_\gamma$ whose endpoints $\bar s^{(\mu(s))}$ are pairwise distinct.
--
--   This turns $\mathrm{Det}_\gamma$ for $k=2$ into a maximum-cardinality matching problem on a bipartite graph with $2^n$ vertices. Every edge joins a must-match profile to a may-match profile, so a matching with $|M_\gamma|$ edges is exactly one covering $M_\gamma$.
--
--   **Formalization Note.** The matching is a map $\mu$ from must-match profiles to agents. Edge $s\to\bar s^{(\mu(s))}$ is used for each $s$. The matching condition is injectivity of $s\mapsto\bar s^{(\mu(s))}$ on $M_\gamma$; disjointness from the sources is automatic, since targets are may-match. The flip is `join i (s i).rev (others s i)`.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Section 3.1 'Reduction to Bipartite Matching', pp. 9-10 (PDF 10-11): definitions of C(s), A_gamma(s), must-match profiles and G_gamma, and the claim 'there exists a gamma-approximate deterministic truthful mechanism if and only if there exists a matching in G_gamma with |M_gamma| edges'; also proof of Theorem 2, p. 26

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios

namespace InterdepComplexity

theorem section_3_1_binary_matching {n : ℕ} (ρ : Fin n → Profile n 2 → ℝ)
    (hρ : ∀ i s, 0 < ρ i s) (σ : SignalOrders n 2) (hirr : ∀ i r t, ¬ σ i r t t)
    (hasym : ∀ i r t t', σ i r t t' → ¬ σ i r t' t) (γ : ℝ) (hγ : 0 < γ) :
    let A : Profile n 2 → Fin n → Prop := fun s i => 1 / γ ≤ ρ i s
    let Cn : Profile n 2 → Fin n → Prop := fun s i => ∃ t, σ i (others s i) (s i) t
    let must : Profile n 2 → Prop := fun s => ∀ i, A s i → Cn s i
    let nb : Profile n 2 → Fin n → Profile n 2 := fun s i => join i (s i).rev (others s i)
    let edge : Profile n 2 → Fin n → Prop := fun s i =>
      σ i (others s i) (s i) (s i).rev ∧ A s i ∧ A (nb s i) i ∧ must s
    ((∃ x ∈ detTruthful σ, ratioD ρ x ≤ γ) ↔
      ∃ μ : Profile n 2 → Fin n, (∀ s, must s → edge s (μ s)) ∧
        ∀ s s', must s → must s' → nb s (μ s) = nb s' (μ s') → s = s') := by sorry

end InterdepComplexity
