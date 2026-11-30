-- Prove2me | Theorems.hex_21.hex_1f.Thm_SplitProperties_secondPart_cast
-- name    : SplitProperties.secondPart_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:24:57.901387+00:00
-- url     : https://prove2.me/theorems/211f0611-c63a-5649-adde-5211a8bdcb04
-- title:
--   Split Properties: second Part cast
-- statement:
--   The Split Properties construction uses the second Part cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L29-L30
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L29-L30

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

theorem SplitProperties.secondPart_cast {x₀' x₁' : X} (γ : Dipath x₀ x₁) (hx₀ : x₀' = x₀) (hx₁ : x₁' = x₁) (T : I) :
  (SecondPart (γ.cast hx₀ hx₁) T) = (SecondPart γ T).cast rfl hx₁ := by sorry
