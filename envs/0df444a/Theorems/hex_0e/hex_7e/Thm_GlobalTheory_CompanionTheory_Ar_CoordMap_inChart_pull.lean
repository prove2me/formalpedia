-- Prove2me | Theorems.hex_0e.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_inChart_pull
-- name    : GlobalTheory.CompanionTheory.Ar.CoordMap.inChart_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:33.623957+00:00
-- url     : https://prove2.me/theorems/0e7e68c3-2497-4488-ad3c-c5d1751f2609
-- title:
--   Coord Map: in Chart pull
-- statement:
--   The Coord Map construction uses the in Chart pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L199-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L199-L204

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ζ : Spec (CommRingCat.of Ω') ⟶ X'}
  {g : X' ⟶ X} {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.CoordMap.inChart_pull (hd : Dominates ζ ξ g i) (w : Cpt ζ) (h : genPt ξ ⤳ g w.1) (c : κ)
    (hc : InChart ξ x c ⟨g w.1, h⟩) : InChart ζ (fun k => i (x k)) c w := by sorry
