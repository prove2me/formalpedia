-- Prove2me | Theorems.hex_30.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_exists_of_goodChart
-- name    : GlobalTheory.CompanionTheory.Ar.CoordExtend.exists_of_goodChart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:31:30.399938+00:00
-- url     : https://prove2.me/theorems/30ab773f-e54e-4bec-a9b6-0552aba82707
-- title:
--   Coord Extend: exists of good Chart
-- statement:
--   The Coord Extend construction uses the exists of good Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L134-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L134-L191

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

theorem GlobalTheory.CompanionTheory.Ar.CoordExtend.exists_of_goodChart {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
    (hT : CoordTie ℤ ξ x) {C : Type} [Field C] (V : ValuationSubring C)
    (zC : Spec (CommRingCat.of C) ⟶ X) (h : genPt ξ ⤳ centre zC) {c : κ}
    (hg : GoodChart V ξ x zC h c) :
    ∃ (z : Spec (CommRingCat.of V) ⟶ X) (hz : genPt ξ ⤳ centre z),
      Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z = zC ∧ InChart ξ x c ⟨centre z, hz⟩ := by sorry
