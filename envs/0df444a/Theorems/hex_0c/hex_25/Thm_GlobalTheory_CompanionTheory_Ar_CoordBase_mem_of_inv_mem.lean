-- Prove2me | Theorems.hex_0c.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_mem_of_inv_mem
-- name    : GlobalTheory.CompanionTheory.Ar.CoordBase.mem_of_inv_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:31:45.87527+00:00
-- url     : https://prove2.me/theorems/0c25f735-e5db-4794-a360-328add5805de
-- title:
--   Coord Base: mem of inv mem
-- statement:
--   The Coord Base construction uses the mem of inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordOverIntOfFiniteOrder.lean#L14-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordOverIntOfFiniteOrder.lean#L14-L45

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.CoordBase.mem_of_inv_mem (S : Subring Ω) {w : Ω} (hw0 : w ≠ 0) (hinv : w⁻¹ ∈ S)
    (hi : IsIntegral ℤ w) : w ∈ S := by sorry
