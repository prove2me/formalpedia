-- Prove2me | Theorems.hex_28.hex_8a.Thm_Montgomery2016_fracCliqueDecomp_of_minDegree
-- name    : Montgomery2016.fracCliqueDecomp_of_minDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:02:10.8964+00:00
-- url     : https://prove2.me/theorems/288a61ed-89f1-5911-847b-3d02aaec796d
-- title:
--   Montgomery2016: frac Clique Decomp of min Degree
-- statement:
--   **Non-partite consequence.** Let `r ≥ 3`. Every graph on `n` vertices with minimum degree at
--   least `(1 − 1/(10⁶r³))n` has a fractional `K_r`-decomposition.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/MontgomerySolution.lean#L87-L92
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/MontgomerySolution.lean#L87-L92

module
public import Mathlib
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Definitions.hex_4a.hex_d2.Def_MontgomerySolution
set_option autoImplicit true
@[expose] public section
public section
open Montgomery2016
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Montgomery2016.fracCliqueDecomp_of_minDegree (r : ℕ) (hr : 3 ≤ r) (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hdeg : ∀ v, (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * Fintype.card V ≤ G.degree v) :
    ∃ w, IsFracCliqueDecomp G r w := by sorry
