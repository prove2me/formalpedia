-- Prove2me | Theorems.hex_31.hex_9c.Thm_GlobalTheory_FerrandPush_upOpen_basicOpen_res
-- name    : GlobalTheory.FerrandPush.upOpen_basicOpen_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:49:54.25281+00:00
-- url     : https://prove2.me/theorems/319cd8b8-25ce-53d8-b8be-958fc3e97b75
-- title:
--   Ferrand Push: up Open basic Open res
-- statement:
--   The Ferrand Push construction uses the up Open basic Open res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandPushoutGoodBasicOpen.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandPushoutGoodBasicOpen.lean#L17-L20

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_dc.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutGoodBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.FerrandPush

theorem GlobalTheory.FerrandPush.upOpen_basicOpen_res {Y₀ Y₁ : Scheme.{0}} (i : Y₀ ⟶ Y₁) [IsClosedImmersion i] [Surjective i]
    (U : Y₀.Opens) (b : Γ(Y₁, upOpen i U)) :
    upOpen i (Y₀.basicOpen ((res i U).hom b)) = Y₁.basicOpen b := by sorry
