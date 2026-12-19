-- Prove2me | Theorems.hex_2e.hex_57.Thm_Erdos617_T31
-- name    : Erdos617.T31
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:53.958095+00:00
-- url     : https://prove2.me/theorems/2e578858-e22b-5aea-9c62-4fd9122947e0
-- title:
--   31 vertices, alpha at most 5: at least 97 edges
-- statement:
--   An admissible 31-vertex set with independence number at most 5 spans at least 97 edges (Sneiderman's T31).
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Big.lean#L119-L173

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.T31 {W : Finset V} (hA : Adm G W) (hc : W.card = 31) (hα : AlphaLe G W 5) :
    194 ≤ P G W := by sorry
