-- Prove2me | Theorems.hex_2b.hex_bc.Thm_GlobalTheory_LocLanglands_LitModel_fieldCompatible_iff_wdRel
-- name    : GlobalTheory.LocLanglands.LitModel.fieldCompatible_iff_wdRel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:44:54.398528+00:00
-- url     : https://prove2.me/theorems/2bbcf5ff-2fe2-5b68-a428-79c56569ef42
-- title:
--   Lit Model: field Compatible iff wd Rel
-- statement:
--   The Lit Model construction uses the field Compatible iff wd Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FieldCompatibleIffWdRel.lean#L94-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FieldCompatibleIffWdRel.lean#L94-L104

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FieldCompatibleIffWdRel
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.LitModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.LocLanglands.LitModel.fieldCompatible_iff_wdRel {E' Ω' : Type} [Field E'] [NumberField E'] [Field Ω'] [Algebra E' Ω']
    [IsAlgClosure E' Ω'] {A' : ValuationSubring Ω'} {w' : HeightOneSpectrum (𝓞 E')} {h' : IsPlaceOver A' w'}
    (rc : IrrGL (w.adicCompletion E) → WD h) (rc' : IrrGL (w'.adicCompletion E') → WD h')
    (hd : ∀ x, (rc x).lpDim = x.1) :
    FieldCompatible rc rc' ↔ ∀ φ j i, PlaceIso A w A' w' φ j i → ∀ x x', RepRel i x x' → WDRel φ (rc x) (rc' x') := by sorry
