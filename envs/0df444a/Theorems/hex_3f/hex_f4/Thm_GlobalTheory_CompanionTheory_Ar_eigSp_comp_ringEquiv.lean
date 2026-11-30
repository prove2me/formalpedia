-- Prove2me | Theorems.hex_3f.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_eigSp_comp_ringEquiv
-- name    : GlobalTheory.CompanionTheory.Ar.eigSp_comp_ringEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:50:55.464947+00:00
-- url     : https://prove2.me/theorems/3ff40831-b902-5c42-8da8-aa3888483286
-- title:
--   Ar: eig Sp comp ring Equiv
-- statement:
--   The Ar construction uses the eig Sp comp ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIntegralAdeleLimitCompatibleIntSystem.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIntegralAdeleLimitCompatibleIntSystem.lean#L8-L11

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_64.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIntegralAdeleLimitCompatibleIntSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.eigSp_comp_ringEquiv : ∀ (R E O : Type) [CommRing R] [AddCommGroup E] [Module R E] [CommRing O] (ρ : O →+* Module.End R E) (s : O ≃+* O) (τ : O →+* R), eigSp (ρ.comp s.toRingHom) (τ.comp s.toRingHom) = eigSp ρ τ := by sorry
