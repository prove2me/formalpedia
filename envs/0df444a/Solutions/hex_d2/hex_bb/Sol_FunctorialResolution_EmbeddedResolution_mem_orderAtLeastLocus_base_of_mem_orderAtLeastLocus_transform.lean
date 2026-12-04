-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.mem_orderAtLeastLocus_base_of_mem_orderAtLeastLocus_transform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:18:55.177258+00:00
-- url     : https://prove2.me/submissions/9a8ef450-0cfa-4ca2-8e5a-c92cddd4ee56

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_62.hex_27.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupSmoothness
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_85.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsChartNormalization
import Definitions.hex_37.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsAddHypersurface
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_1b.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_BlowupDerivativeIdealBound
import Definitions.hex_be.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_PowerContainmentAndOrderLocus
import Definitions.hex_61.hex_de.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_ControlledTransformOrderBound
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_88.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtGenericPoint
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_f1.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactHypersurface
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_a0.hex_e1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactCoordinate
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_d4.hex_bb.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactStrictTransform
import Theorems.hex_33.hex_74.Thm_FunctorialResolution_EmbeddedResolution_eq_controlledTransform_of_mul_eq_comap
import Theorems.hex_77.hex_a6.Thm_FunctorialResolution_EmbeddedResolution_le_iff_forall_stalkIdeal_le
import Theorems.hex_a1.hex_a6.Thm_FunctorialResolution_EmbeddedResolution_orderAt_controlledTransform_le
import Theorems.hex_91.hex_33.Thm_FunctorialResolution_EmbeddedResolution_orderAt_le_iff_notMem_orderAtLeastLocus
import Theorems.hex_7c.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_orderAt_le_of_le
import Theorems.hex_81.hex_65.Thm_FunctorialResolution_EmbeddedResolution_stalkIdeal_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace FunctorialResolution.EmbeddedResolution
section
variable (k : Type u) [Field k] {P₁ : Scheme.{u}} (q : P₁ ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType q]
end
section
private theorem mul_le_right_idealSheafData {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [le_iff_forall_stalkIdeal_le]
  intro x
  rw [stalkIdeal_mul]
  exact Ideal.mul_le.2 fun r _ s hs => Ideal.mul_mem_left _ _ hs
private theorem mul_le_left_idealSheafData {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ I := by
  rw [le_iff_forall_stalkIdeal_le]
  intro x
  rw [stalkIdeal_mul]
  exact Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right _ _ hr
end
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (hZ : HasStrictNormalCrossingsWith p Z E) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (htr : Blowup.exceptionalIdeal π Z ^ μ * A₁ = A.comap π) (y : P₁) (hy : y ∈ orderAtLeastLocus A₁ μ) :
    π.base y ∈ orderAtLeastLocus A μ := by
  by_contra hcon
  have hsucc : μ - 1 + 1 = μ := by omega
  have hz : orderAt A (π.base y) ≤ ((μ - 1 : ℕ) : ℕ∞) := by
    rw [orderAt_le_iff_notMem_orderAtLeastLocus, hsucc]
    exact hcon
  have hA' : A ≤ Z ^ (μ - 1) := by
    refine le_trans hA ?_
    have hpow : Z ^ μ = Z ^ (μ - 1) * Z := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow]
    exact mul_le_left_idealSheafData _ _
  have hEA : Blowup.exceptionalIdeal π Z * A₁ = controlledTransform π Z A (μ - 1) hπ hA' := by
    refine eq_controlledTransform_of_mul_eq_comap π Z A (μ - 1) hπ hA' _ ?_
    calc Blowup.exceptionalIdeal π Z ^ (μ - 1) * (Blowup.exceptionalIdeal π Z * A₁)
        = Blowup.exceptionalIdeal π Z ^ (μ - 1 + 1) * A₁ := by rw [pow_succ, mul_assoc]
      _ = A.comap π := by rw [hsucc]; exact htr
  have h1 := orderAt_controlledTransform_le k p π Z E hZ hπ A (μ - 1) hA' (π.base y) hz y rfl
  rw [← hEA] at h1
  have hle : Blowup.exceptionalIdeal π Z * A₁ ≤ A₁ := mul_le_right_idealSheafData _ _
  have h2 : orderAt A₁ y ≤ ((μ - 1 : ℕ) : ℕ∞) := le_trans (orderAt_le_of_le hle y) h1
  rw [orderAt_le_iff_notMem_orderAtLeastLocus, hsucc] at h2
  exact h2 hy
end FunctorialResolution.EmbeddedResolution
