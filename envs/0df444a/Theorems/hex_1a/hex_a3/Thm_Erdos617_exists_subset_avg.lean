-- Prove2me | Theorems.hex_1a.hex_a3.Thm_Erdos617_exists_subset_avg
-- name    : Erdos617.exists_subset_avg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:38:58.317662+00:00
-- url     : https://prove2.me/theorems/1aa37cb1-4ce6-5b9c-8b34-e877ea529e46
-- title:
--   Some q-subset carries at most the average share of edges
-- statement:
--   For $q \le |W|$ there is $S \subseteq W$ with $|S| = q$ and $P(S)\,|W|(|W|-1) \le P(W)\,q(q-1)$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Tools.lean#L35-L75

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.exists_subset_avg (W : Finset V) (q : ℕ) (hq : q ≤ W.card) :
    ∃ S ⊆ W, S.card = q ∧
      P G S * (W.card * (W.card - 1)) ≤ P G W * (q * (q - 1)) := by sorry
