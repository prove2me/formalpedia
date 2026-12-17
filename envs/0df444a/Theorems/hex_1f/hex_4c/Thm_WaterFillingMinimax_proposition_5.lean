-- Prove2me | Theorems.hex_1f.hex_4c.Thm_WaterFillingMinimax_proposition_5
-- name    : WaterFillingMinimax.proposition_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:25:12.783139+00:00
-- url     : https://prove2.me/theorems/1f4cc486-9568-55d9-917a-5825b2bc6b9e
-- title:
--   Proposition 5 — reorderings preserving each offline node's neighbour order preserve water-filling ($x_t=\hat x_{\sigma(t)}$)
-- statement:
--   Let $E\in\mathcal E_{n,m,q}$. Let $\sigma$ be a permutation of $[m]$ such that $t<s\Rightarrow\sigma(t)<\sigma(s)$ for every offline node $i$ and all $t,s\in\Gamma_i(E)$. Let $\hat E$ be given by $\hat N_t=N_{\sigma^{-1}(t)}$ and $\hat q_t=q_{\sigma^{-1}(t)}$. Then the water-filling allocations satisfy $x_t=\hat x_{\sigma(t)}$ for all $t$, and $\mathrm{WF}(E)\sim\mathrm{WF}(\hat E)$.
--
--   Differences from the source:
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Proposition 5, p. 31

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Proposition 5** (water-filling preserving permutations; Banerjee, Deo-Campo Vuong and
Kleinberg, *Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Proposition 5,
p. 31). Let `E ∈ E_{n,m,q}` and let `σ` be a permutation of `[m]` with `t < s ⇒ σ(t) < σ(s)` for
every offline node `i` and all `t, s ∈ Γ_i(E)`. Let `Ê` have `N̂_t = N_{σ⁻¹(t)}`,
`q̂_t = q_{σ⁻¹(t)}`. Then the water-filling allocations satisfy `x_t = x̂_{σ(t)}` for all `t`,
and hence `WF(E) ∼ WF(Ê)`.

Formalization Note: `Ê = permuteSeq E σ.symm` (`Ê_u = E_{σ⁻¹ u}`); online nodes are `Fin m`
(0-based), which changes no order comparison. -/
theorem proposition_5 {n m : ℕ} {q : ℝ} (E : Fin m → Request n) (hE : E ∈ seqClass n m q)
    (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i : Fin n, ∀ t ∈ Gamma E i, ∀ s ∈ Gamma E i, t < s → σ t < σ s) :
    (∀ t : Fin m, wfAlloc E t = wfAlloc (permuteSeq E σ.symm) (σ t)) ∧
    MajEquiv (WF E) (WF (permuteSeq E σ.symm)) := by sorry

end WaterFillingMinimax
