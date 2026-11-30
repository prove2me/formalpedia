-- Prove2me | Theorems.hex_32.hex_ec.Thm_GlobalTheory_Mem_R3_LiftForms_span_image_inf
-- name    : GlobalTheory.Mem.R3.LiftForms.span_image_inf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:31.237553+00:00
-- url     : https://prove2.me/theorems/32ec15ec-d51a-50f0-960d-95602b0a29e2
-- title:
--   Lift Forms: span image inf
-- statement:
--   The Lift Forms construction uses the span image inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanImageSpan.lean#L43-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanImageSpan.lean#L43-L175

import Mathlib
import Definitions.hex_24.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemPrimeOf
import Definitions.hex_15.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanImageSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftForms
variable {K K' : Type} [Field K] [Field K'] [NumberField K] [NumberField K'] (φ : K →+* K')

theorem GlobalTheory.Mem.R3.LiftForms.span_image_inf {n : ℕ} (X : Submodule (𝓞 K) (Fin n → K)) (V : Submodule K (Fin n → K)) :
    Submodule.span (𝓞 K') ((fun (x : Fin n → K) k => φ (x k)) '' (X : Set (Fin n → K))) ⊓
      (Submodule.span K' ((fun (x : Fin n → K) k => φ (x k)) '' (V : Set (Fin n → K)))).restrictScalars (𝓞 K') =
    Submodule.span (𝓞 K') ((fun (x : Fin n → K) k => φ (x k)) ''
      ((X ⊓ V.restrictScalars (𝓞 K) : Submodule (𝓞 K) (Fin n → K)) : Set (Fin n → K))) := by sorry
