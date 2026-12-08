-- Prove2me | Theorems.hex_34.hex_a5.Thm_Prove2MeBraunBrueggeTheta_theta_optimizer
-- name    : Prove2MeBraunBrueggeTheta.theta_optimizer
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:39:22.887747+00:00
-- url     : https://prove2.me/theorems/34a59ffb-3c97-527d-ae67-c2b5e74856bc
-- title:
--   Exact facet maximum and every optimal path triple
-- statement:
--   At each n≥10, all positive three-path lengths of total n+1 give at most the facet count of the source’s triple, with equality exactly at the permutations of that triple. The four cases encode the stated parity and balance of the paths. [Original source](https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/braun-bruegge-bicyclic-facets/THETA-MAXIMIZER.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/braun-bruegge-bicyclic-facets/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/BraunBrueggeThetaOptimizer.lean)
-- source:
--   Braun and Bruegge, Facets of Symmetric Edge Polytopes for Graphs with Few Edges, Conjecture 33, arXiv version 5.3, https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf

import Definitions.hex_7f.hex_c4.Def_Prove2MeBraunBrueggeTheta

open Prove2MeBraunBrueggeTheta

open scoped BigOperators

theorem Prove2MeBraunBrueggeTheta.theta_optimizer (n : ℕ) (_hn : 10 ≤ n) (length : Fin 3 → ℕ)
    (_hp : ∀ i, 0 < length i) (_hs : ∑ i, length i = n+1) :
    facetCount (thetaGraph length) ≤ facetCount (thetaGraph (optimalLengths n)) ∧
    (facetCount (thetaGraph length) = facetCount (thetaGraph (optimalLengths n)) ↔
      ∃ e : Equiv.Perm (Fin 3), length ∘ e = optimalLengths n) := by sorry
