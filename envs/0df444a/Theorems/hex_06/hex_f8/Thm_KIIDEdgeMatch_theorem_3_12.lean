-- Prove2me | Theorems.hex_06.hex_f8.Thm_KIIDEdgeMatch_theorem_3_12
-- name    : KIIDEdgeMatch.theorem_3_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:41.365541+00:00
-- url     : https://prove2.me/theorems/06f8ae5c-0340-5523-9e89-079568f93fa3
-- title:
--   Theorem 3.12 — Boosted Suggested Matching (ϵ = 0.0034, ρ = 0.98) is 0.6342-competitive
-- statement:
--   **Theorem 3.12.** Boosted Suggested Matching is at least $0.6342$-competitive for online matching with KIID edge arrivals.
--
--   Formally: with the parameters of the proof, $\epsilon = 0.0034$ and $\rho_0 = 0.98$ (and $\rho = 1$ when $\mathrm{LP}^* < (1-\epsilon)\,n$), there is $N$ such that for every type-graph $G$ with $\nu(G)\ge N$ and every maximum matching $M^*$ fed to the algorithm, $\mathbb E[\mathrm{ALG}]\ge 0.6342\cdot \mathbb E[\mathrm{OPT}]$.
--
--   Differences from the source:
--   - reading: 'we assume that n and m are sufficiently large' (p. 7) and footnote 5 (o(1) terms omitted) → ∃ N, ∀ type-graph G with ν(G) ≥ N (m ≥ ν(G) follows); reason: the paper's standing convention for 'α-competitive'; each proof's final bound exceeds the printed constant, which absorbs the omitted o(1)
--   - reading: 'Boosted Suggested Matching' → BSM(ϵ, ρ₀) with (ϵ, ρ₀) = (0.0034, 0.98), adaptive ρ = 1 when LP* < (1 − ϵ)n, for every maximum matching M*; reason: these are the parameters fixed in the proof (p. 16, PDF 17); the paper allows any maximum matching M*
--   - encoding: E[ALG], E[OPT] over KIID arrivals and the algorithm's internal randomness → finite uniform averages over E^m (`expect`) and the backward value recursion `algValue` over (arrival, decision) histories; reason: uniform i.i.d. arrivals give exactly these averages; a history-dependent selection probability is a behavioural strategy, which by Kuhn's theorem represents every randomized online algorithm
--   - encoding: every type-graph G(V, E) → finite types `V E : Type u` with a `TypeGraph V E`; reason: every finite instance is isomorphic to one in any universe
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Theorem 3.12, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_7a.hex_8a.Def_KIIDEdgeMatch_Core_Algorithms

universe u

namespace KIIDEdgeMatch

open Classical

/-- **Theorem 3.12** (arXiv:2606.16537v1, p. 16, PDF 17): Boosted Suggested Matching is at least
0.6342-competitive for online matching with KIID edge arrivals. The algorithm is the one of the
proof: `ϵ = 0.0034`, `ρ = 0.98` (and `ρ = 1` when `LP* < (1 − ϵ)·n`), fed with any maximum matching
`M*`; "competitive" is read with `n = ν(G)` sufficiently large (p. 7, footnote 5). -/
theorem theorem_3_12 :
    ∃ N : ℕ, ∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E), N ≤ G.nu →
      ∀ M : Finset E, G.IsMaxMatching M →
        0.6342 * G.expOpt ≤ G.expAlg (G.bsmAlg M 0.0034 0.98) := by sorry

end KIIDEdgeMatch
