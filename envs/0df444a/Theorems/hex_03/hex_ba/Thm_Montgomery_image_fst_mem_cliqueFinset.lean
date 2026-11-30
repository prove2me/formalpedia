-- Prove2me | Theorems.hex_03.hex_ba.Thm_Montgomery_image_fst_mem_cliqueFinset
-- name    : Montgomery.image_fst_mem_cliqueFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:11:23.422368+00:00
-- url     : https://prove2.me/theorems/03badc12-bfc6-4183-ba0f-fc1f48027d03
-- title:
--   Montgomery: image fst mem clique Finset
-- statement:
--   The projection of an `r`-clique of the blow-up is an `r`-clique of `G`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L72-L87
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L72-L87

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

theorem Montgomery.image_fst_mem_cliqueFinset {T : Finset (V × Fin r)}
    (hT : T ∈ (blowUp G r).cliqueFinset r) : T.image Prod.fst ∈ G.cliqueFinset r := by sorry
