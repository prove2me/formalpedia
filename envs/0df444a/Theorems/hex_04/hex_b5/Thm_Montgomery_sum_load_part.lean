-- Prove2me | Theorems.hex_04.hex_b5.Thm_Montgomery_sum_load_part
-- name    : Montgomery.sum_load_part
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:08:18.515455+00:00
-- url     : https://prove2.me/theorems/04b528f4-6634-4109-9ea9-d7db349f149f
-- title:
--   Montgomery: sum load part
-- statement:
--   **The vertex identity.** For `i ≠ part p`, summing the loads of `p` with the vertices of part
--   `i` gives the weight on the cliques through `p`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L185-L196
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L185-L196

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.sum_load_part (hG : IsPartite G part) (ψ : Finset V → ℝ) (p : V) (i : Fin r)
    (hi : i ≠ part p) :
    ∑ q ∈ P part i, load r G ψ p q = vload r G ψ p := by sorry
