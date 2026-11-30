-- Prove2me | Theorems.hex_15.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_coord_point_extends
-- name    : GlobalTheory.CompanionTheory.Ar.coord_point_extends
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:18:32.922807+00:00
-- url     : https://prove2.me/theorems/15d11947-8b0e-4eb9-9b11-c71e491225c9
-- title:
--   Ar: coord point extends
-- statement:
--   The Ar construction uses the coord point extends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L251-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L251-L266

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
open CoordExtend

theorem GlobalTheory.CompanionTheory.Ar.coord_point_extends : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (κ : Type) [Finite κ] (x : κ → Ω), CoordTie ℤ ξ x →
    ∀ (C : Type) [Field C] (V : ValuationSubring C) (zC : Spec (CommRingCat.of C) ⟶ X),
    genPt ξ ⤳ centre zC →
    ∃! z : Spec (CommRingCat.of V) ⟶ X, genPt ξ ⤳ centre z ∧
      Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z = zC := by sorry
