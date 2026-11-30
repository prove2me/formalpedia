-- Prove2me | Theorems.hex_14.hex_0d.Thm_Montgomery_exists_fracDecomp
-- name    : Montgomery.exists_fracDecomp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:26:09.619655+00:00
-- url     : https://prove2.me/theorems/140d77fd-7c4b-4bd0-b4d2-3a76e707ecf7
-- title:
--   Montgomery: exists frac Decomp
-- statement:
--   **Theorem 1.1.**
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L460-L465
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L460-L465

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

theorem Montgomery.exists_fracDecomp (hr : 3 ≤ r) {n : ℕ}
    (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3))) (hdiv : Divisible G part) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by sorry
