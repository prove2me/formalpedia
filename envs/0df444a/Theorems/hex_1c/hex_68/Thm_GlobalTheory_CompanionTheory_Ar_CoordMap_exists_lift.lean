-- Prove2me | Theorems.hex_1c.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_exists_lift
-- name    : GlobalTheory.CompanionTheory.Ar.CoordMap.exists_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:15.912258+00:00
-- url     : https://prove2.me/theorems/1c6856ae-be19-4c41-aa0b-321e0e3d99ce
-- title:
--   Coord Map: exists lift
-- statement:
--   The Coord Map construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L161-L167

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
variable {ξ : Spec (CommRingCat.of Ω) ⟶ W}

theorem GlobalTheory.CompanionTheory.Ar.CoordMap.exists_lift (V : W.Opens) (ξ : Spec (CommRingCat.of Ω) ⟶ W) (h : genPt ξ ∈ V) :
    ∃ ζ : Spec (CommRingCat.of Ω) ⟶ V.toScheme, ζ ≫ V.ι = ξ := by sorry
