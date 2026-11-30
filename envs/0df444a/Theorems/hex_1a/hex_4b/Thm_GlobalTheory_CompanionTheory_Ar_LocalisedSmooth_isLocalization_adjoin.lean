-- Prove2me | Theorems.hex_1a.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LocalisedSmooth_isLocalization_adjoin
-- name    : GlobalTheory.CompanionTheory.Ar.LocalisedSmooth.isLocalization_adjoin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:08:19.016524+00:00
-- url     : https://prove2.me/theorems/1a4bff1b-5477-493a-a808-cf34e5f1a9c3
-- title:
--   Localised Smooth: is Localization adjoin
-- statement:
--   The Localised Smooth construction uses the is Localization adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothMapLocalizationCompat.lean#L50-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothMapLocalizationCompat.lean#L50-L119

import Mathlib
import Definitions.hex_73.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothMapLocalizationCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocalisedSmooth

theorem GlobalTheory.CompanionTheory.Ar.LocalisedSmooth.isLocalization_adjoin {Ω : Type} [Field Ω] [CharZero Ω] (A : Subalgebra ℤ Ω)
    (S : Subalgebra ℚ Ω) [Algebra A S] (hι : ∀ a : A, ((algebraMap A S a : S) : Ω) = a)
    (c : A) (N : ℕ) (hN : N ≠ 0) (h : Ω) (h0 : h ≠ 0) (hc : (c : Ω) = N * h)
    (hS : S = Algebra.adjoin ℚ (insert h⁻¹ (A : Set Ω))) :
    IsLocalization (denomMonoid c) S := by sorry
