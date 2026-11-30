-- Prove2me | Theorems.hex_2d.hex_37.Thm_Montgomery_cliqueBound_le
-- name    : Montgomery.cliqueBound_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:05:11.096209+00:00
-- url     : https://prove2.me/theorems/2d379806-4dc6-40cf-88f4-17e75e9f4377
-- title:
--   Montgomery: clique Bound le
-- statement:
--   The pointwise bound of Lemma 5.6 by a sum of overlap terms.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L97-L125
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L97-L125

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.cliqueBound_le {n : ℕ} (hk : (0 : ℝ) < k G part univ) (K K' : Finset V) :
    cliqueBound G part n K K' ≤
      (10 ^ 3 * n ^ 2 * r ^ 2 + 10 ^ 4 * n ^ 3 * r * (#(K' ∩ K) : ℝ) +
        10 ^ 4 * n ^ 4 * ((#(K' ∩ K)).choose 2 : ℝ)) / k G part univ := by sorry
