-- Prove2me | Theorems.hex_20.hex_06.Thm_GlobalTheory_CompanionTheory_LocHom_isLocalizedModule_compRight_away
-- name    : GlobalTheory.CompanionTheory.LocHom.isLocalizedModule_compRight_away
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:11.465035+00:00
-- url     : https://prove2.me/theorems/2006aeb8-fbdb-5e9e-97ca-d922ae3a0aa9
-- title:
--   Loc Hom: is Localized Module comp Right away
-- statement:
--   The Loc Hom construction uses the is Localized Module comp Right away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizedModuleBaseChange.lean#L84-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizedModuleBaseChange.lean#L84-L128

import Mathlib
import Definitions.hex_4e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHom
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.LocHom.isLocalizedModule_compRight_away :
    ∀ (R P C C' : Type) [CommRing R] [CommRing C] [CommRing C'] [Algebra R C] [Algebra R C']
      (f t : R) [AddCommGroup P] [Module R P]
      [Module (Localization.Away f) P] [IsScalarTower R (Localization.Away f) P]
      [Module.Finite (Localization.Away f) P]
      [Module.Projective (Localization.Away f) P], IsUnit (algebraMap R C f) →
      ∀ c : C →ₐ[R] C',
      IsLocalizedModule (Submonoid.powers t) c.toLinearMap →
      IsLocalizedModule (Submonoid.powers t)
        (LinearMap.compRight R c.toLinearMap : (P →ₗ[R] C) →ₗ[R] (P →ₗ[R] C')) := by sorry
