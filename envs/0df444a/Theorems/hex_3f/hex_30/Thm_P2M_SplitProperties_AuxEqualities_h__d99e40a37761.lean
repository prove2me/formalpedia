-- Prove2me | Theorems.hex_3f.hex_30.Thm_P2M_SplitProperties_AuxEqualities_h__d99e40a37761
-- name    : P2M_SplitProperties_AuxEqualities_h__d99e40a37761
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:24:31.415576+00:00
-- url     : https://prove2.me/theorems/3f302a72-659f-5777-8470-69bda20eed07
-- title:
--   P2 M Split Properties Aux Equalities h  d99e40a37761: P2 M Split Properties Aux Equalities h  d99e40a37761
-- statement:
--   The P2 M Split Properties Aux Equalities h  d99e40a37761 construction uses the P2 M Split Properties Aux Equalities h  d99e40a37761 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L481-L481
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean#L481-L481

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

theorem P2M_SplitProperties_AuxEqualities_h__d99e40a37761 (n : ℕ) : (n + 1 + 1 : ℝ) ≠ 0 := by sorry

alias «SplitProperties».«AuxEqualities».«h₃» := P2M_SplitProperties_AuxEqualities_h__d99e40a37761
