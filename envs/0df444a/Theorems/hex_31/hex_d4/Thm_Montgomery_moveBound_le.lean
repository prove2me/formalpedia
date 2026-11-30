-- Prove2me | Theorems.hex_31.hex_d4.Thm_Montgomery_moveBound_le
-- name    : Montgomery.moveBound_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:54:52.353529+00:00
-- url     : https://prove2.me/theorems/31d4b614-2dbc-56b9-86d1-fa737459da9c
-- title:
--   Montgomery: move Bound le
-- statement:
--   The bound of Lemma 5.2 (A4) in terms of a bound on `C`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L97-L117
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean#L97-L117

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.moveBound_le {n : ℕ} {w : V} {zw : V → ℝ} {Ww K : Finset V} {Cmax : ℝ}
    (hC : n * ∑ u ∈ K with G.Adj w u, |zw u| + 2 * ∑ u ∈ G.neighborFinset w, |zw u| ≤ Cmax) :
    moveBound G part n w zw Ww K ≤ ind (w ∈ K) * (2 * n * Cmax / k G part univ) +
      ind ((K ∩ Ww).Nonempty) * (4 * n * Cmax / (#Ww * k G part univ)) := by sorry
