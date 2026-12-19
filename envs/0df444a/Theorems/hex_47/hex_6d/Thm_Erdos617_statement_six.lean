-- Prove2me | Theorems.hex_47.hex_6d.Thm_Erdos617_statement_six
-- name    : Erdos617.statement_six
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:36.952969+00:00
-- url     : https://prove2.me/theorems/476d9837-3609-5106-af14-44558a92e51c
-- title:
--   Erdős Problem 617 holds for r = 6
-- statement:
--   The Erdős–Gyárfás statement holds for $r = 6$: in every 6-colouring of the edges of $K_{37}$ there are 7 vertices spanning a $K_7$ that misses at least one colour.
--
--   _Role:_ part of a complete formal proof of Erdős Problem 617 (erdosproblems.com/617) for $r = 6$: every 6-colouring of the edges of $K_{37}$ has 7 vertices whose $K_7$ misses a colour. The proof formalises R. Sneiderman's argument (github.com/Robby955/erdos-617-fixed-cases). Here $G$ is the graph of one colour class, $P(W)$ is twice the number of edges inside $W$, $\mathrm{dg}(v,W)$ the number of neighbours of $v$ in $W$, $\mathrm{cr}(A,B)$ the number of ordered adjacent pairs from $A$ to $B$, and $W$ is admissible if every 7 vertices of $W$ span at most 16 edges. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Main.lean#L188-L189

import Mathlib
import Definitions.hex_31.hex_57.Def_E617_Main

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617

theorem Erdos617.statement_six : Statement 6 := by sorry
