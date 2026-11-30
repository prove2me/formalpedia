-- Prove2me | Theorems.hex_0b.hex_4d.Thm_SplitProperties_secondPart_image
-- name    : SplitProperties.secondPart_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:24:27.425842+00:00
-- url     : https://prove2.me/theorems/0b4dae75-0a03-5a93-a2d2-108d24f4b939
-- title:
--   Split Properties: second Part image
-- statement:
--   The Split Properties construction uses the second Part image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L140-L186
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L140-L186

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
import Theorems.hex_55.hex_be.Thm_interp_left_mem_I

set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties

theorem SplitProperties.secondPart_image (γ : Dipath x₀ x₁) (T a b : I) (h_ab : a ≤ b):
    (SecondPart γ T) '' Icc a b = γ '' Icc
      ⟨σ T * a + T, interp_left_mem_I T a⟩
      ⟨σ T * b + T, interp_left_mem_I T b⟩ := by sorry
