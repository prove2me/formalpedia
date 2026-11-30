-- Prove2me | Theorems.hex_07.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_exists_goodChart
-- name    : GlobalTheory.CompanionTheory.Ar.CoordExtend.exists_goodChart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:31:35.416402+00:00
-- url     : https://prove2.me/theorems/07fa1620-ed7c-4def-888d-625cf24c8a7d
-- title:
--   Coord Extend: exists good Chart
-- statement:
--   The Coord Extend construction uses the exists good Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L97-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L97-L132

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.CoordExtend.exists_goodChart {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} [Finite κ] {x : κ → Ω}
    (hT : CoordTie ℤ ξ x) {C : Type} [Field C] (V : ValuationSubring C)
    (zC : Spec (CommRingCat.of C) ⟶ X) (h : genPt ξ ⤳ centre zC) : ∃ c, GoodChart V ξ x zC h c := by sorry
