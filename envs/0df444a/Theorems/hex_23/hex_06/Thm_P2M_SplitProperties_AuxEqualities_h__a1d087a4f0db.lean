-- Prove2me | Theorems.hex_23.hex_06.Thm_P2M_SplitProperties_AuxEqualities_h__a1d087a4f0db
-- name    : P2M_SplitProperties_AuxEqualities_h__a1d087a4f0db
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:26:08.765102+00:00
-- url     : https://prove2.me/theorems/230652a7-04a8-55e6-8640-c86bf0900113
-- title:
--   P2 M Split Properties Aux Equalities h  a1d087a4f0db: P2 M Split Properties Aux Equalities h  a1d087a4f0db
-- statement:
--   The P2 M Split Properties Aux Equalities h  a1d087a4f0db construction uses the P2 M Split Properties Aux Equalities h  a1d087a4f0db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L484-L489
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L484-L489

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
variable {x₂ : X}
open SplitProperties.AuxEqualities

theorem P2M_SplitProperties_AuxEqualities_h__a1d087a4f0db (n : ℕ) : (↑n + 1 + 1 : ℝ) / (↑n + ↑n + 1 + 1 + 1 + 1) = 2⁻¹ := by sorry

alias «SplitProperties».«AuxEqualities».«h₆» := P2M_SplitProperties_AuxEqualities_h__a1d087a4f0db
