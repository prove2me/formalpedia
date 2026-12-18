-- Prove2me | Theorems.hex_1e.hex_f7.Thm_UpperTheory_TNZ_P_sumList_charPol_lpZero
-- name    : UpperTheory.TNZ.P_sumList.charPol_lpZero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:13:32.916142+00:00
-- url     : https://prove2.me/theorems/1ef77aa2-8bdf-5f88-a666-984c63a9c05f
-- title:
--   P sum List: char Pol lp Zero
-- statement:
--   The P sum List construction uses the char Pol lp Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSumList.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSumList.lean#L45-L48

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_e5.hex_90.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSumList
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.P_sumList
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem UpperTheory.TNZ.P_sumList.charPol_lpZero (σ : Weil h) : (WD.lpZero h).charPol σ = 1 := by sorry
