-- Prove2me | Theorems.hex_04.hex_6b.Thm_Erdos1182_dichotomy
-- name    : Erdos1182.dichotomy
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:56:50.499666+00:00
-- url     : https://prove2.me/theorems/046b9e42-0933-52ce-83f0-4909736ddc63
-- title:
--   The degree dichotomy
-- statement:
--   The degree dichotomy: either `C` has a triangle, or every graph on `n` vertices lies in `Cᶜ`, or every vertex of `C` has at most `n - 1` neighbours.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L99-L111

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.dichotomy {W : Type*} [Fintype W] (C : SimpleGraph W) [DecidableRel C.Adj] {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ ∨
      ∀ x, (univ.filter (C.Adj x)).card ≤ n - 1 := by sorry
