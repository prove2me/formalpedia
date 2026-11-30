-- Prove2me | Theorems.hex_07.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_coordTie_mul
-- name    : GlobalTheory.CompanionTheory.Ar.CoordBase.coordTie_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:32:07.045989+00:00
-- url     : https://prove2.me/theorems/07cf867b-0469-48d5-839f-2e1802efac8e
-- title:
--   Coord Base: coord Tie mul
-- statement:
--   The Coord Base construction uses the coord Tie mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordOverIntOfFiniteOrder.lean#L164-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordOverIntOfFiniteOrder.lean#L164-L246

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
variable {o : Type} [CommRing o] [Algebra o Ω] {κ M : Type} {x : κ → Ω} {w : M → Ω} {m₀ : M}

theorem GlobalTheory.CompanionTheory.Ar.CoordBase.coordTie_mul (hT : CoordTie o ξ x) (hwo : ∀ m, w m ∈ (algebraMap o Ω).range) (h0 : w m₀ = 1)
    (hint : ∀ m, IsIntegral ℤ (w m))
    (hgen : ∀ S : Subring Ω, (∀ m, w m ∈ S) → ∀ r : o, algebraMap o Ω r ∈ S) :
    CoordTie ℤ ξ (fun j : κ × M => w j.2 * x j.1) := by sorry
