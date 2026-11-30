-- Prove2me | Theorems.hex_30.hex_04.Thm_GlobalTheory_T_regular_local_ring_fraction_field
-- name    : GlobalTheory.T.regular_local_ring_fraction_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:03.971776+00:00
-- url     : https://prove2.me/theorems/30042f4b-3bf1-50e9-a88a-8c2fab136221
-- title:
--   T: regular local ring fraction field
-- statement:
--   The T construction uses the regular local ring fraction field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularLocalRingFractionFieldStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularLocalRingFractionFieldStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularLocalRingFractionField
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_1d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularLocalRingFractionFieldStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.regular_local_ring_fraction_field : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X), IsCptGen ξ → ∀ p : Cpt ξ, IsFractionRing (regAt ξ p) Ω := by sorry
