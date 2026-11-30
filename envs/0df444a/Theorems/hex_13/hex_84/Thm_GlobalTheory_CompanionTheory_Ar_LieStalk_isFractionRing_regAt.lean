-- Prove2me | Theorems.hex_13.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_LieStalk_isFractionRing_regAt
-- name    : GlobalTheory.CompanionTheory.Ar.LieStalk.isFractionRing_regAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:08:49.381238+00:00
-- url     : https://prove2.me/theorems/13840d6d-fe65-5ac1-a153-c04d1f200341
-- title:
--   Lie Stalk: is Fraction Ring reg At
-- statement:
--   The Lie Stalk construction uses the is Fraction Ring reg At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularLocalRingFractionField.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularLocalRingFractionField.lean#L37-L43

import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_e2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularLocalRingFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk

theorem GlobalTheory.CompanionTheory.Ar.LieStalk.isFractionRing_regAt : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X), IsCptGen ξ →
    ∀ p : Cpt ξ, IsFractionRing (regAt ξ p) Ω := by sorry
