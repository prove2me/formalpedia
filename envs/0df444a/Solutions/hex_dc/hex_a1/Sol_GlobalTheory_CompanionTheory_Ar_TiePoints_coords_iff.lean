-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePoints.coords_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:32.740413+00:00
-- url     : https://prove2.me/submissions/77988a8f-a282-44b6-8885-e6d8c0c7a38c

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Theorems.hex_5f.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_unique
import Theorems.hex_02.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_mul
import Theorems.hex_96.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
variable {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.TiePoints
theorem _root_.solution (hξ : IsCptGen ξ) {w : (Σ k, J k) → R} (hz : CoordsAt ξ y z w)
    (w' : (Σ k, J k) → R) :
    CoordsAt ξ y z w' ↔ ∃ a : K → Rˣ, w' = fun p => (a p.1 : R) * w p := by
  constructor
  · intro hz'
    have key : ∀ k, ∃ a : Rˣ, ∀ i, w' ⟨k, i⟩ = a * w ⟨k, i⟩ := by
      intro k
      obtain ⟨c, hc⟩ := hz.1 k
      obtain ⟨c', hc'⟩ := hz'.1 k
      obtain ⟨hy, hw⟩ := hz.2 k c hc
      obtain ⟨hy', hw'⟩ := hz'.2 k c' hc'
      obtain ⟨r1, v1, e1⟩ := hw c'
      obtain ⟨r2, v2, e2⟩ := hw' c
      have hm := valAt_mul hξ v1 v2
      have h11 : y ⟨k, c'⟩ / y ⟨k, c⟩ * (y ⟨k, c⟩ / y ⟨k, c'⟩) = 1 := by field_simp
      rw [h11] at hm
      have hr : r1 * r2 = 1 := valAt_unique hξ hm (valAt_one hξ v1.1)
      have hu : IsUnit (w ⟨k, c'⟩) := by
        rw [e1]
        exact (IsUnit.of_mul_eq_one _ hr).mul hc
      obtain ⟨_, hw3⟩ := hz.2 k c' hu
      refine ⟨hc'.unit * hu.unit⁻¹, fun i => ?_⟩
      obtain ⟨r3, v3, e3⟩ := hw3 i
      obtain ⟨r4, v4, e4⟩ := hw' i
      have e34 : r3 = r4 := valAt_unique hξ v3 v4
      have hinv : ((hu.unit⁻¹ : Rˣ) : R) * w ⟨k, c'⟩ = 1 := hu.val_inv_mul
      rw [e4, e3, e34, Units.val_mul, IsUnit.unit_spec]
      calc r4 * w' ⟨k, c'⟩ = r4 * w' ⟨k, c'⟩ * (((hu.unit⁻¹ : Rˣ) : R) * w ⟨k, c'⟩) := by
            rw [hinv, mul_one]
        _ = _ := by ring
    choose a ha using key
    exact ⟨a, funext fun p => ha p.1 p.2⟩
  · rintro ⟨a, e⟩
    subst e
    refine ⟨fun k => ?_, fun k c hu => ?_⟩
    · obtain ⟨c, hc⟩ := hz.1 k
      exact ⟨c, (a k).isUnit.mul hc⟩
    · have hu' : IsUnit (w ⟨k, c⟩) := (IsUnit.mul_iff.1 hu).2
      obtain ⟨hy, hw⟩ := hz.2 k c hu'
      refine ⟨hy, fun i => ?_⟩
      obtain ⟨r, v, e⟩ := hw i
      refine ⟨r, v, ?_⟩
      change (a k : R) * w ⟨k, i⟩ = r * ((a k : R) * w ⟨k, c⟩)
      rw [e]
      ring
end GlobalTheory.CompanionTheory.Ar.TiePoints
