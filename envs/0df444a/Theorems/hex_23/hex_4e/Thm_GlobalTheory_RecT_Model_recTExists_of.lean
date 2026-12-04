-- Prove2me | Theorems.hex_23.hex_4e.Thm_GlobalTheory_RecT_Model_recTExists_of
-- name    : GlobalTheory.RecT.Model.recTExists_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:52:40.030507+00:00
-- url     : https://prove2.me/theorems/234ee484-bb86-5bd6-8df6-117b0e089221
-- title:
--   Model: rec TExists of
-- statement:
--   The Model construction uses the rec TExists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsRecTOfIsRec.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsRecTOfIsRec.lean#L37-L40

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

theorem GlobalTheory.RecT.Model.recTExists_of (hL : GlobalTheory.Published.LocalLanglandsGL) (hT : GlobalTheory.Published.DepthZeroTypeInertia) : RecTExists := by sorry
