-- Prove2me | Theorems.hex_15.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrameOpen_mem_regAt_genPt
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen.mem_regAt_genPt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:37:00.468633+00:00
-- url     : https://prove2.me/theorems/15f5c558-97ee-4674-948e-73f0fbff80ee
-- title:
--   Frame Open: mem reg At gen Pt
-- statement:
--   The Frame Open construction uses the mem reg At gen Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameNearGenericPoint.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameNearGenericPoint.lean#L9-L18

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_96.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameNearGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen

theorem GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen.mem_regAt_genPt {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    (hξ : IsCptGen ξ) (a : Ω) : a ∈ regAt ξ (⟨genPt ξ, specializes_rfl⟩ : Cpt ξ) := by sorry
