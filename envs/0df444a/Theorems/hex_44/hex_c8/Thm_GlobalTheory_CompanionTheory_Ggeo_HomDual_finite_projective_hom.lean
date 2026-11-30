-- Prove2me | Theorems.hex_44.hex_c8.Thm_GlobalTheory_CompanionTheory_Ggeo_HomDual_finite_projective_hom
-- name    : GlobalTheory.CompanionTheory.Ggeo.HomDual.finite_projective_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:07:26.262694+00:00
-- url     : https://prove2.me/theorems/44c80501-9a6c-4286-87c7-c22441ab68fd
-- title:
--   Hom Dual: finite projective hom
-- statement:
--   The Hom Dual construction uses the finite projective hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualModuleFiniteProjective.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualModuleFiniteProjective.lean#L16-L23

import Mathlib
import Definitions.hex_d6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.HomDual

theorem GlobalTheory.CompanionTheory.Ggeo.HomDual.finite_projective_hom : ∀ (R P : Type) [CommRing R] (f : R) [AddCommGroup P] [Module R P]
    [Module (Localization.Away f) P] [IsScalarTower R (Localization.Away f) P]
    [Module.Finite (Localization.Away f) P] [Module.Projective (Localization.Away f) P],
    Module.Finite (Localization.Away f) (P →ₗ[R] Localization.Away f) ∧
      Module.Projective (Localization.Away f) (P →ₗ[R] Localization.Away f) := by sorry
