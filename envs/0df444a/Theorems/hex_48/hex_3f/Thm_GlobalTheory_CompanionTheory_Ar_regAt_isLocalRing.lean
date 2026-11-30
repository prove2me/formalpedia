-- Prove2me | Theorems.hex_48.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_regAt_isLocalRing
-- name    : GlobalTheory.CompanionTheory.Ar.regAt_isLocalRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:06:19.127398+00:00
-- url     : https://prove2.me/theorems/483f523f-0a2c-4ed7-b7f8-75bcb3217b74
-- title:
--   Ar: reg At is Local Ring
-- statement:
--   The Ar construction uses the reg At is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NotInFibreOfIsUnit.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NotInFibreOfIsUnit.lean#L14-L15

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_5b.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NotInFibreOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.regAt_isLocalRing (q : Cpt ξ) : IsLocalRing (regAt ξ q) := by sorry
