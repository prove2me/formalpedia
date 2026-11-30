-- Prove2me | Theorems.hex_0e.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_TwModule_twMod_smul
-- name    : GlobalTheory.CompanionTheory.Ar.TwModule.twMod_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:19:25.667684+00:00
-- url     : https://prove2.me/theorems/0e71be56-709d-58ad-b058-42a1c4bc2b23
-- title:
--   Tw Module: tw Mod smul
-- statement:
--   The Tw Module construction uses the tw Mod smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwistedModuleFiniteProjectiveRank.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwistedModuleFiniteProjectiveRank.lean#L11-L12

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_2e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwModule
open GlobalTheory.CompanionTheory.Ar
variable {O : Type} [CommRing O] (s : O ≃+* O) (L : Type) [AddCommGroup L] [Module O L]

theorem GlobalTheory.CompanionTheory.Ar.TwModule.twMod_smul (c : O) (x : L) :
    (c • (show TwMod s L from x) : TwMod s L) = (show TwMod s L from s c • x) := by sorry
