-- Prove2me | Theorems.hex_33.hex_a1.Thm_GlobalTheory_T_tower_i5_of_reference
-- name    : GlobalTheory.T.tower_i5_of_reference
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:20:25.234394+00:00
-- url     : https://prove2.me/theorems/33a1eae2-ea76-5d5e-a3df-51940cdb27b5
-- title:
--   T: tower i5 of reference
-- statement:
--   The T construction uses the tower i5 of reference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfReferenceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI5OfReferenceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReference
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_66.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfReferenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tower_i5_of_reference : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (II : IntersectionSystem) (R : T.Comp → RootModel Ψ N), IsIntersectionSystem II → HasRef T R → (∀ c, RefLower (R c)) → T.I5 II := by sorry
