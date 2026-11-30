-- Prove2me | Theorems.hex_0f.hex_12.Thm_SplitProperties_secondPart_range
-- name    : SplitProperties.secondPart_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:26:58.10976+00:00
-- url     : https://prove2.me/theorems/0f126d3f-1af7-5665-baa5-b34b40b18a7c
-- title:
--   Split Properties: second Part range
-- statement:
--   The Split Properties construction uses the second Part range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L188-L191
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L188-L191

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties

theorem SplitProperties.secondPart_range (γ : Dipath x₀ x₁) (T : I) :
    range (SecondPart γ T) = γ '' Icc T 1  := by sorry
