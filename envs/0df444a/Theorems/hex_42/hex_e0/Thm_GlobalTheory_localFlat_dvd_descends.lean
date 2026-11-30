-- Prove2me | Theorems.hex_42.hex_e0.Thm_GlobalTheory_localFlat_dvd_descends
-- name    : GlobalTheory.localFlat_dvd_descends
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:24.862537+00:00
-- url     : https://prove2.me/theorems/42e0e8c8-18f1-473c-8798-8fa96381f741
-- title:
--   Global Theory: local Flat dvd descends
-- statement:
--   The Global Theory construction uses the local Flat dvd descends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorInvolutionAlgebraProperties.lean#L6-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorInvolutionAlgebraProperties.lean#L6-L30

import Mathlib
import Definitions.hex_8a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorInvolutionAlgebraProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalization

theorem GlobalTheory.localFlat_dvd_descends : ∀ (B D : Type) [CommRing B] [CommRing D] [Algebra B D] [Module.Flat B D] (Q : Ideal D) [Q.IsPrime] (f b : B), algebraMap B (Localization.AtPrime Q) b ∈ Ideal.span {algebraMap B (Localization.AtPrime Q) f} → ∃ s : B, s ∉ Q.comap (algebraMap B D) ∧ s * b ∈ Ideal.span {f} := by sorry
