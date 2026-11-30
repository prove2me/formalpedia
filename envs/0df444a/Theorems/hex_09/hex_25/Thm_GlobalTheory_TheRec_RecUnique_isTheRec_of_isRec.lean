-- Prove2me | Theorems.hex_09.hex_25.Thm_GlobalTheory_TheRec_RecUnique_isTheRec_of_isRec
-- name    : GlobalTheory.TheRec.RecUnique.isTheRec_of_isRec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:17:09.571851+00:00
-- url     : https://prove2.me/theorems/09257074-e937-5a9e-a458-cef04deeae0f
-- title:
--   Rec Unique: is The Rec of is Rec
-- statement:
--   The Rec Unique construction uses the is The Rec of is Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsTheRecOfIsRec.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsTheRecOfIsRec.lean#L27-L29

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TheRec
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.TheRec.RecUnique.isTheRec_of_isRec (H : RecUnique) {h : IsPlaceOver A w} {rc : IrrGL (w.adicCompletion E) → WD h}
    (hrc : IsRec h rc) : IsTheRec h rc := by sorry
