-- Prove2me | Theorems.hex_05.hex_e8.Thm_P2M_UpperTheory_TNZ_Isotypic__orth_ne_2affca5c7a74
-- name    : P2M_UpperTheory_TNZ_Isotypic__orth_ne_2affca5c7a74
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:31:14.075542+00:00
-- url     : https://prove2.me/theorems/05e8da69-73e6-5109-8d7e-92cae117c5ff
-- title:
--   P2 M Upper Theory TNZ Isotypic  orth ne 2affca5c7a74: P2 M Upper Theory TNZ Isotypic  orth ne 2affca5c7a74
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  orth ne 2affca5c7a74 construction uses the P2 M Upper Theory TNZ Isotypic  orth ne 2affca5c7a74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L51-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L51-L61

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [Fintype Γ]
omit [AddCommGroup V] [Module ℂ V]

theorem P2M_UpperTheory_TNZ_Isotypic__orth_ne_2affca5c7a74 {χ χ' : Γ →* ℂˣ} (hc : χ ≠ χ') : ∑ g, (((χ g)⁻¹ : ℂˣ) : ℂ) * (χ' g : ℂ) = 0 := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«orth_ne» := P2M_UpperTheory_TNZ_Isotypic__orth_ne_2affca5c7a74
