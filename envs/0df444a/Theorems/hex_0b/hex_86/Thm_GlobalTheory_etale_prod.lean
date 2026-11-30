-- Prove2me | Theorems.hex_0b.hex_86.Thm_GlobalTheory_etale_prod
-- name    : GlobalTheory.etale_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:42.285857+00:00
-- url     : https://prove2.me/theorems/0b864593-486e-436b-add0-758301554758
-- title:
--   Global Theory: etale prod
-- statement:
--   The Global Theory construction uses the etale prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleProdOfEtale.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleProdOfEtale.lean#L22-L26

import Mathlib
import Definitions.hex_6e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleProdOfEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open GlobalTheory.EtaleProd

theorem GlobalTheory.etale_prod : ∀ (B A₁ A₂ : Type) [CommRing B] [CommRing A₁] [CommRing A₂] [Algebra B A₁] [Algebra B A₂], Algebra.Etale B A₁ → Algebra.Etale B A₂ → Algebra.Etale B (A₁ × A₂) := by sorry
