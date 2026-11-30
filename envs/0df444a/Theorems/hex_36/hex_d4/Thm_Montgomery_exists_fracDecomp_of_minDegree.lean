-- Prove2me | Theorems.hex_36.hex_d4.Thm_Montgomery_exists_fracDecomp_of_minDegree
-- name    : Montgomery.exists_fracDecomp_of_minDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:13:42.731299+00:00
-- url     : https://prove2.me/theorems/36d49b53-a223-4c15-80d1-fee062a9efa5
-- title:
--   Montgomery: exists frac Decomp of min Degree
-- statement:
--   **Non-partite consequence.**
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L193-L202
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L193-L202

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Montgomery.exists_fracDecomp_of_minDegree (hr : 3 ≤ r) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * Fintype.card V ≤ G.degree v) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by sorry
