-- Prove2me | Theorems.hex_31.hex_05.Thm_GlobalTheory_EtC_GmStep_laurentPi_bijective
-- name    : GlobalTheory.EtC.GmStep.laurentPi_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:54:58.102731+00:00
-- url     : https://prove2.me/theorems/3105d458-a05b-533a-9fe3-d595ddaac8ca
-- title:
--   Gm Step: laurent Pi bijective
-- statement:
--   The Gm Step construction uses the laurent Pi bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PropFTopHolds.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PropFTopHolds.lean#L7-L34

import Mathlib
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_5e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PropFTopHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep

theorem GlobalTheory.EtC.GmStep.laurentPi_bijective : ∀ (n : ℕ) (B : Fin n → Type) [∀ j, CommRing (B j)], Function.Bijective (Pi.ringHom (fun j => laurentMap (Pi.evalRingHom B j)) : LaurentPolynomial (∀ j, B j) →+* ∀ j, LaurentPolynomial (B j)) := by sorry
