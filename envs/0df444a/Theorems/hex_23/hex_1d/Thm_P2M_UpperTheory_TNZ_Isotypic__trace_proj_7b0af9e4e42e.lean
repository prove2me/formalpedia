-- Prove2me | Theorems.hex_23.hex_1d.Thm_P2M_UpperTheory_TNZ_Isotypic__trace_proj_7b0af9e4e42e
-- name    : P2M_UpperTheory_TNZ_Isotypic__trace_proj_7b0af9e4e42e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:25:45.770784+00:00
-- url     : https://prove2.me/theorems/231daae9-6176-5a61-91c6-9b2c14bd2f1d
-- title:
--   P2 M Upper Theory TNZ Isotypic  trace proj 7b0af9e4e42e: P2 M Upper Theory TNZ Isotypic  trace proj 7b0af9e4e42e
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  trace proj 7b0af9e4e42e construction uses the P2 M Upper Theory TNZ Isotypic  trace proj 7b0af9e4e42e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L98-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L98-L101

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_13.hex_68.Thm_Formalism_LFunctionChainParameters_HilbertSchmidtNormSquare_trace_proj
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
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

theorem P2M_UpperTheory_TNZ_Isotypic__trace_proj_7b0af9e4e42e [FiniteDimensional ℂ V] (R : Γ →* Module.End ℂ V) (χ : Γ →* ℂˣ) :
    LinearMap.trace ℂ V (proj R χ) =
      (Fintype.card Γ : ℂ)⁻¹ * ∑ g, (((χ g)⁻¹ : ℂˣ) : ℂ) * LinearMap.trace ℂ V (R g) := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«trace_proj» := P2M_UpperTheory_TNZ_Isotypic__trace_proj_7b0af9e4e42e
