-- Prove2me | Theorems.hex_35.hex_b6.Thm_P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__not_const_57df1213c4d2
-- name    : P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__not_const_57df1213c4d2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:21:04.284696+00:00
-- url     : https://prove2.me/theorems/35b6c7b0-8513-50ad-8804-7435e6df3678
-- title:
--   P2 M Global Theory Loc Langlands Local Langlands Existence  not const 57df1213c4d2: P2 M Global Theory Loc Langlands Local Langlands Existence  not const 57df1213c4d2
-- statement:
--   The P2 M Global Theory Loc Langlands Local Langlands Existence  not const 57df1213c4d2 construction uses the P2 M Global Theory Loc Langlands Local Langlands Existence  not const 57df1213c4d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsIrrWDLpZero.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsIrrWDLpZero.lean#L88-L93

import Mathlib
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_90.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsIrrWDLpZero_0c9cee1e39edfe19
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.Whittaker GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.LocalLanglandsExistence₂
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__not_const_57df1213c4d2 (y : WD h) : ¬ IsRecLit h fun _ => y := by sorry

alias «GlobalTheory».«LocLanglands».«LocalLanglandsExistence₂».«not_const» := P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__not_const_57df1213c4d2
