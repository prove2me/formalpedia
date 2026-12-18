-- Prove2me | Theorems.hex_32.hex_95.Thm_UpperTheory_TNZ_P_spLat_dich
-- name    : UpperTheory.TNZ.P_spLat.dich
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:08:07.647948+00:00
-- url     : https://prove2.me/theorems/32957706-3513-51aa-bc94-072b82c5c6bb
-- title:
--   P sp Lat: dich
-- statement:
--   The P sp Lat construction uses the dich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpLat.lean#L26-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpLat.lean#L26-L55

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_0b.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpLat
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.SmGL
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.P_spLat
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] {I : Representation ℂ Γ V}

theorem UpperTheory.TNZ.P_spLat.dich {A : Type} [AddCommGroup A] [Module ℂ A] {α : Representation ℂ Γ A} (hα : α.IsIrreducible)
    (X Y S : Subrepresentation I) (e : (subQuot Y X).Equiv α) :
    Y ⊓ S ≤ X ∨ Y ≤ S ⊔ X := by sorry
