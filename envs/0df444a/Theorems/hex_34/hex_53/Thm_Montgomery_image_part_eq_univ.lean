-- Prove2me | Theorems.hex_34.hex_53.Thm_Montgomery_image_part_eq_univ
-- name    : Montgomery.image_part_eq_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:24:44.821301+00:00
-- url     : https://prove2.me/theorems/3453a1d9-8444-58da-8668-287861ac3697
-- title:
--   Montgomery: image part eq univ
-- statement:
--   An `r`-clique of an `r`-partite graph meets every part.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L160-L164
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L160-L164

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

theorem Montgomery.image_part_eq_univ (hG : IsPartite G part) {K : Finset V}
    (hK : K ∈ G.cliqueFinset r) : K.image part = univ := by sorry
