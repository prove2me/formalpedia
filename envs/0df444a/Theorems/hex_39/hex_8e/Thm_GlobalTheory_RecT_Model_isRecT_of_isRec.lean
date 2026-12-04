-- Prove2me | Theorems.hex_39.hex_8e.Thm_GlobalTheory_RecT_Model_isRecT_of_isRec
-- name    : GlobalTheory.RecT.Model.isRecT_of_isRec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:02.487103+00:00
-- url     : https://prove2.me/theorems/398efe6d-d207-532f-879f-d04fb0d5e0b0
-- title:
--   Model: is Rec T of is Rec
-- statement:
--   The Model construction uses the is Rec T of is Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsRecTOfIsRec.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsRecTOfIsRec.lean#L17-L35

import Mathlib
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_d1.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRecTOfIsRec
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.GLq
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.RecT GlobalTheory.RecT.Model
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.RecT.Model.isRecT_of_isRec (hT : GlobalTheory.Published.DepthZeroTypeInertia) {rc : IrrGL (w.adicCompletion E) → WD h}
    (hrec : IsRec h rc) : IsRecT h rc := by sorry
