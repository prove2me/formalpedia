-- Prove2me | Theorems.hex_33.hex_76.Thm_Montgomery_vload_const
-- name    : Montgomery.vload_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:37:18.591023+00:00
-- url     : https://prove2.me/theorems/3376d107-a902-5d65-84a5-e9ae44b4daf2
-- title:
--   Montgomery: vload const
-- statement:
--   The Montgomery construction uses the vload const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L380-L381
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L380-L381

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.vload_const (c : ℝ) (p : V) : vload r G (fun _ => c) p = c * zVert r G p := by sorry
