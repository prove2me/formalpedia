-- Prove2me | Theorems.hex_1d.hex_48.Thm_Erdos1182_big_nbhd
-- name    : Erdos1182.big_nbhd
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:56:54.043942+00:00
-- url     : https://prove2.me/theorems/1d480f7e-08f8-5361-99b6-5a8453bf2676
-- title:
--   If some vertex x of C has at least n neighbours, then either C has a triangle, or the neighbourhood of x is a clique of Cᶜ and every graph on n vertic
-- statement:
--   If some vertex `x` of `C` has at least `n` neighbours, then either `C` has a triangle, or the neighbourhood of `x` is a clique of `Cᶜ` and every graph on `n` vertices embeds in `Cᶜ`.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L65-L87

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.big_nbhd {W : Type*} [Fintype W] (C : SimpleGraph W) [DecidableRel C.Adj] (x : W) {n : ℕ}
    (hx : n ≤ (univ.filter (C.Adj x)).card) (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ := by sorry
