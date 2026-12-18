-- Prove2me | Theorems.hex_39.hex_8c.Thm_P2M_UpperTheory_TNZ_Isotypic__orth_self_d29aca60a448
-- name    : P2M_UpperTheory_TNZ_Isotypic__orth_self_d29aca60a448
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:20:26.787092+00:00
-- url     : https://prove2.me/theorems/398c34ff-1951-5eea-a6d0-a042c2c69640
-- title:
--   P2 M Upper Theory TNZ Isotypic  orth self d29aca60a448: P2 M Upper Theory TNZ Isotypic  orth self d29aca60a448
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  orth self d29aca60a448 construction uses the P2 M Upper Theory TNZ Isotypic  orth self d29aca60a448 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L47-L48

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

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

theorem P2M_UpperTheory_TNZ_Isotypic__orth_self_d29aca60a448 (χ : Γ →* ℂˣ) : ∑ g, (((χ g)⁻¹ : ℂˣ) : ℂ) * (χ g : ℂ) = (Fintype.card Γ : ℂ) := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«orth_self» := P2M_UpperTheory_TNZ_Isotypic__orth_self_d29aca60a448
