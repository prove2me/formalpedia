-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Reg.ker_ne_bot_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:48:20.244478+00:00
-- url     : https://prove2.me/submissions/7b40a6cb-f5b5-4d6b-b65a-1338fb855108

import Mathlib
import Definitions.hex_11.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TopLeOfClosedPoint
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralNthRootTestModelPoint
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_e4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianTorsionFiniteAndMulNSurjective
import Definitions.hex_f6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointValuationRingLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.Sl.Reg
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Reg
namespace GlobalTheory.CompanionTheory.Ar.Sl.Reg
theorem _root_.solution (L : Type) [Field L] [NumberField L] (k : Type) [Field k] [Finite k] (a : 𝓞 L →+* k) :
    RingHom.ker a ≠ ⊥ := by
  intro h
  have hinj : Function.Injective a := (RingHom.injective_iff_ker_eq_bot a).2 h
  have : Infinite (𝓞 L) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 L) Nat.cast_injective
  exact not_finite_iff_infinite.2 this (Finite.of_injective a hinj)
end GlobalTheory.CompanionTheory.Ar.Sl.Reg
