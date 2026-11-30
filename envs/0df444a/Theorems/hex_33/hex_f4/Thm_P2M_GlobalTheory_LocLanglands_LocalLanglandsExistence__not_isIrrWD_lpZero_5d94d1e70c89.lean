-- Prove2me | Theorems.hex_33.hex_f4.Thm_P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__not_isIrrWD_lpZero_5d94d1e70c89
-- name    : P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__not_isIrrWD_lpZero_5d94d1e70c89
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:20:57.549137+00:00
-- url     : https://prove2.me/theorems/33f4e041-b728-5fc6-b46c-c2bc7d7c3d6f
-- title:
--   P2 M Global Theory Loc Langlands Local Langlands Existence  not is Irr WD lp Zero 5d94d1e70c89: P2 M Global Theory Loc Langlands Local Langlands Existence  not is Irr WD lp Zero 5d94d1e70c89
-- statement:
--   The P2 M Global Theory Loc Langlands Local Langlands Existence  not is Irr WD lp Zero 5d94d1e70c89 construction uses the P2 M Global Theory Loc Langlands Local Langlands Existence  not is Irr WD lp Zero 5d94d1e70c89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsIrrWDLpZero.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsIrrWDLpZero.lean#L29-L35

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

theorem P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__not_isIrrWD_lpZero_5d94d1e70c89 : ¬ IsIrrWD (WD.lpZero h) := by sorry

alias «GlobalTheory».«LocLanglands».«LocalLanglandsExistence₂».«not_isIrrWD_lpZero» := P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__not_isIrrWD_lpZero_5d94d1e70c89
