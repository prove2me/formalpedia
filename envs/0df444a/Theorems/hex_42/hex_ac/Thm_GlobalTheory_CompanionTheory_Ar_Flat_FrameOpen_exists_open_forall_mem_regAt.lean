-- Prove2me | Theorems.hex_42.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrameOpen_exists_open_forall_mem_regAt
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen.exists_open_forall_mem_regAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:37:04.112179+00:00
-- url     : https://prove2.me/theorems/42ac82eb-7a34-4f3d-be9c-faf3719294ab
-- title:
--   Frame Open: exists open forall mem reg At
-- statement:
--   The Frame Open construction uses the exists open forall mem reg At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameNearGenericPoint.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameNearGenericPoint.lean#L20-L32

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.FrameOpen.exists_open_forall_mem_regAt {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
    (hξ : IsCptGen ξ) (S : Finset Ω) :
    ∃ W : X.Opens, genPt ξ ∈ W ∧ ∀ q : Cpt ξ, q.1 ∈ W → ∀ a ∈ S, a ∈ regAt ξ q := by sorry
