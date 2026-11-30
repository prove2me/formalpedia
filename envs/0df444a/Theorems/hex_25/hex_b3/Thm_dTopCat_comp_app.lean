-- Prove2me | Theorems.hex_25.hex_b3.Thm_dTopCat_comp_app
-- name    : dTopCat.comp_app
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:18:34.84517+00:00
-- url     : https://prove2.me/theorems/25b360f5-fc4b-5c73-bc8c-d669970acc31
-- title:
--   d Top Cat: comp app
-- statement:
--   The d Top Cat construction uses the comp app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dTop.lean#L47-L48
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dTop.lean#L47-L48

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Elementwise
import Definitions.hex_81.hex_fb.Def_Lean4_dTop
set_option autoImplicit true
open DirectedMap
open CategoryTheory
universe u
attribute [instance] dTopCat.str
open dTopCat

theorem dTopCat.comp_app {X Y Z : dTopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
  (f ≫ g : X → Z) x = g (f x) := by sorry
