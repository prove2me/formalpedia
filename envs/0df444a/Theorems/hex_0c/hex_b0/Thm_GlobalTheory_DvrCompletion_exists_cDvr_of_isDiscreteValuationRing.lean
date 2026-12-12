-- Prove2me | Theorems.hex_0c.hex_b0.Thm_GlobalTheory_DvrCompletion_exists_cDvr_of_isDiscreteValuationRing
-- name    : GlobalTheory.DvrCompletion.exists_cDvr_of_isDiscreteValuationRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:18:11.542867+00:00
-- url     : https://prove2.me/theorems/0cb0f5a3-c459-5725-8844-fb69de17b671
-- title:
--   Dvr Completion: exists c Dvr of is Discrete Valuation Ring
-- statement:
--   The Dvr Completion construction uses the exists c Dvr of is Discrete Valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCDvrOfIsDiscreteValuationRing.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCDvrOfIsDiscreteValuationRing.lean#L7-L10

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteTraitOverClosedPointModification
import Definitions.hex_8f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCDvrOfIsDiscreteValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DvrCompletion

theorem GlobalTheory.DvrCompletion.exists_cDvr_of_isDiscreteValuationRing : ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A], ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsLocalRing V), GlobalTheory.LN.CDvr V ∧ ∃ ι : A →+* V, Function.Injective ι ∧ IsLocalHom ι := by sorry
