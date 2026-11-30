-- Prove2me | Theorems.hex_1c.hex_95.Thm_Montgomery_exists_fracDecomp_small
-- name    : Montgomery.exists_fracDecomp_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:07:43.529303+00:00
-- url     : https://prove2.me/theorems/1c957c3a-8895-436d-bc94-e5404a96dfd0
-- title:
--   Montgomery: exists frac Decomp small
-- statement:
--   **Theorem 1.1, small case**: a complete `r`-partite graph.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L229-L244
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L229-L244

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

theorem Montgomery.exists_fracDecomp_small (hr : 3 ≤ r) {n : ℕ}
    (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3))) (hsmall : n < 10 ^ 6 * r ^ 3) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by sorry
