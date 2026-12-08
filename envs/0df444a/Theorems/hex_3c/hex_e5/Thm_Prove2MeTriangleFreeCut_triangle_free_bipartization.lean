-- Prove2me | Theorems.hex_3c.hex_e5.Thm_Prove2MeTriangleFreeCut_triangle_free_bipartization
-- name    : Prove2MeTriangleFreeCut.triangle_free_bipartization
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:51:46.303709+00:00
-- url     : https://prove2.me/theorems/3ce53ce2-2117-5b50-ab71-6674d47decd5
-- title:
--   The one-twenty-fifth cut bound for every finite triangle-free graph
-- statement:
--   Each finite triangle-free simple graph on n vertices has a two-coloring for which at most n²/25 unordered edges have endpoints of the same color. [Original source](https://www.erdosproblems.com/23) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-23-vega/README.md)
-- source:
--   Erdős, triangle-free bipartization conjecture, Erdős Problems #23, https://www.erdosproblems.com/23

import Definitions.hex_56.hex_ae.Def_Prove2MeTriangleFreeCut

open Prove2MeTriangleFreeCut

open scoped BigOperators

theorem Prove2MeTriangleFreeCut.triangle_free_bipartization (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    ∃ c : Fin n → Bool, 25 * (sameColorOrderedEdges G c) ≤ 2*n^2 := by sorry
