-- Prove2me | Theorems.hex_23.hex_00.Thm_Erdos617_sum_dg_colours
-- name    : Erdos617.sum_dg_colours
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:26.73538+00:00
-- url     : https://prove2.me/theorems/2300eecf-3f73-5ba3-b263-9caf0f922421
-- title:
--   Colour degrees add up
-- statement:
--   The degrees of $x$ into $W$ in the $k$ colour graphs add up to $|W \setminus \{x\}|$.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Main.lean#L53-L64

import Mathlib
import Definitions.hex_31.hex_57.Def_E617_Main

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {n k : ℕ} (χ : Sym2 (Fin n) → Fin k)

theorem Erdos617.sum_dg_colours (x : Fin n) (W : Finset (Fin n)) :
    ∑ c : Fin k, dg (colourGraph χ c) x W = (W.erase x).card := by sorry
