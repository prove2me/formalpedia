-- Prove2me | Theorems.hex_3f.hex_99.Thm_GlobalTheory_EtaleProd_etale_fam
-- name    : GlobalTheory.EtaleProd.etale_fam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:03.572524+00:00
-- url     : https://prove2.me/theorems/3f993e3c-9672-554b-9df9-b619e954ca34
-- title:
--   Etale Prod: etale fam
-- statement:
--   The Etale Prod construction uses the etale fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleProdOfEtale.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleProdOfEtale.lean#L14-L16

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
open GlobalTheory GlobalTheory.EtaleProd

theorem GlobalTheory.EtaleProd.etale_fam (B A₁ A₂ : Type) [CommRing B] [CommRing A₁] [CommRing A₂] [Algebra B A₁] [Algebra B A₂]
    (h₁ : Algebra.Etale B A₁) (h₂ : Algebra.Etale B A₂) : ∀ i, Algebra.Etale B (fam A₁ A₂ i) := by sorry
