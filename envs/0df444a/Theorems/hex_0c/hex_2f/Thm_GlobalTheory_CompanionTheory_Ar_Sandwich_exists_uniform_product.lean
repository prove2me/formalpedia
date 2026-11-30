-- Prove2me | Theorems.hex_0c.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_uniform_product
-- name    : GlobalTheory.CompanionTheory.Ar.Sandwich.exists_uniform_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:07:15.257335+00:00
-- url     : https://prove2.me/theorems/0c2f5f6d-44e1-5b3e-b2f5-eb79ed062480
-- title:
--   Sandwich: exists uniform product
-- statement:
--   The Sandwich construction uses the exists uniform product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenProjectorDenominator.lean#L49-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenProjectorDenominator.lean#L49-L76

import Mathlib
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_ec.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open NumberField Polynomial GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.Sandwich.exists_uniform_product (W : Finset (𝓞 E)) :
    ∃ x : 𝓞 E, x ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] (V : Type) [AddCommGroup V] [Module Ω V]
      (ρ : 𝓞 E →+* Module.End Ω V) (σ : 𝓞 E →+* Ω),
      ∃ T ∈ opRing ρ σ, (∀ w ∈ W, (ρ w - scal V σ w) * T = 0) ∧ ∀ v ∈ eigSp ρ σ, T v = σ x • v := by sorry
