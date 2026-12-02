-- Prove2me | Theorems.hex_24.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_im_tz_form__3e24bc78bf9e
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_im_tz_form__3e24bc78bf9e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:30:18.516338+00:00
-- url     : https://prove2.me/theorems/247277ad-215b-5b90-b53d-e0b8a6e4baf0
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Univ im tz form  3e24bc78bf9e: P2 M Global Theory Companion Theory Ar Cusp Univ im tz form  3e24bc78bf9e
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Univ im tz form  3e24bc78bf9e construction uses the P2 M Global Theory Companion Theory Ar Cusp Univ im tz form  3e24bc78bf9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelTransformSymplecticImaginary.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelTransformSymplecticImaginary.lean#L90-L91

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_06.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelTransformSymplecticImaginary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_im_tz_form__3e24bc78bf9e : ∀ {I : Type} [Fintype I] [DecidableEq I] (Z : Matrix I I ℂ), Zᵀ = Z → (1 - Zᴴ * Z).PosDef → ∀ z w : I → ℂ, (tz Z z ⬝ᵥ (1 - Zᴴ * Z)⁻¹ *ᵥ star (tz Z w)).im = (z ⬝ᵥ star w).im := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«Univ».«im_tz_form'» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_im_tz_form__3e24bc78bf9e
