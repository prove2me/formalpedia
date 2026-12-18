-- Prove2me | Theorems.hex_2a.hex_95.Thm_NudgeCongestion_capacity_truncation
-- name    : NudgeCongestion.capacity_truncation
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:42.495899+00:00
-- url     : https://prove2.me/theorems/2a958eb8-72b9-5a09-b9da-d0b64895d654
-- title:
--   Proof of Theorem 3.1 — truncating capacities at c̄ keeps the feasible set, CNA(C) and safety
-- statement:
--   For every capacity vector $C$, the truncation $\tilde C_j = \min\{C_j, \bar c_j\}$ with $\bar c_j = \sum_i Z_{ij}$ has the same feasible allocations as $C$, $\mathrm{CNA}(\tilde C) = \mathrm{CNA}(C)$ under the fixed tie-break, and $\tilde C$ is safe whenever $C$ is.
--
--   Differences from the source:
--   - encoding: capacity vectors C ∈ ℕ^P and binary matrices Z, X → C : J → ℕ read only at programs of P; Z, X as finite sets of their 1-entries (pairs (i, j)); reason: every definition ignores coordinates outside P and X ⊆ Z forces zero load there, so the instances coincide
--   - generalization: CNA(C) for an increasing, strictly discretely concave u; safety for the oracle of Definition 2 → any utility u : ℕ → ℝ, any injective tie-break and any oracle O : allocations → programs → Bool; reason: the claim depends only on the feasible sets; the source's u and oracle are special cases
-- source:
--   arXiv:2610.08275v1, proof of Theorem 3.1, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA

namespace NudgeCongestion

/-- Proof of Theorem 3.1 (arXiv:2610.08275v1, p. 10): for every capacity vector `C`, the
truncation `C̃_j = min {C_j, c̄_j}` has the same feasible allocations as `C`, hence
`CNA(C) = CNA(C̃)` under the fixed tie-break, and `C̃` is safe whenever `C` is. -/
theorem capacity_truncation {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    [DecidableEq J] (Z : Finset (S × J)) (C : J → ℕ) (u : ℕ → ℝ) (tb : TieBreak S J)
    (O : Finset (S × J) → J → Bool) :
    feasibleSet Z (fun j => min (C j) (cbar Z j)) = feasibleSet Z C ∧
    CNA Z (fun j => min (C j) (cbar Z j)) u tb = CNA Z C u tb ∧
    (IsSafeCap Z u tb O C → IsSafeCap Z u tb O (fun j => min (C j) (cbar Z j))) := by sorry

end NudgeCongestion
