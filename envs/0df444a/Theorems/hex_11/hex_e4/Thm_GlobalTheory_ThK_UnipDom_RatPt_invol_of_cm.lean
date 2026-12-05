-- Prove2me | Theorems.hex_11.hex_e4.Thm_GlobalTheory_ThK_UnipDom_RatPt_invol_of_cm
-- name    : GlobalTheory.ThK.UnipDom.RatPt.invol_of_cm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:40:26.779484+00:00
-- url     : https://prove2.me/theorems/11e4312f-d2dd-5c2c-a700-aef2ea30035a
-- title:
--   Rat Pt: invol of cm
-- statement:
--   The Rat Pt construction uses the invol of cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordinateSurjective.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordinateSurjective.lean#L131-L135

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form

theorem GlobalTheory.ThK.UnipDom.RatPt.invol_of_cm {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (e : E) : σ (σ e) = e := by sorry
