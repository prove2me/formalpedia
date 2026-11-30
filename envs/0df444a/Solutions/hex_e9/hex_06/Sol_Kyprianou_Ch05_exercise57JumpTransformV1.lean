-- Prove2me | solution 1 for Kyprianou.Ch05.exercise57JumpTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:20:46.475405+00:00
-- url     : https://prove2.me/submissions/30911ab3-6df6-46ec-856c-f70735d9af34

import Theorems.hex_1c.hex_0d.Thm_Kyprianou_Ch05_unkilledZeroExponentForcesAllZeroV1
import Theorems.hex_ea.hex_51.Thm_Kyprianou_Ch05_zeroExponentJointPassageMomentV1
import Theorems.hex_dc.hex_e1.Thm_Kyprianou_Ch05_unkilledExponentPositiveAllFromPathV1
import Theorems.hex_dd.hex_d3.Thm_Kyprianou_Ch05_twoMarkIntegratedPassageMomentV1
import Theorems.hex_8d.hex_25.Thm_Kyprianou_Ch05_twoMarkJumpDeficitLIntegralV1
import Theorems.hex_55.hex_e4.Thm_Kyprianou_Ch05_killedLaplaceExponent_nonneg
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_7d.hex_ce.Thm_Kyprianou_Ch05_potentialSigmaFiniteOfFiniteLaplaceV1
import Theorems.hex_f7.hex_69.Thm_Kyprianou_Ch05_potentialSupportNonnegative
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

open Set
open scoped Topology
/-- Exercise 5.7(i) by the weighted positive crossing law and Laplace factorisation. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft) :
(∀ beta gamma q : Real, 0 ≤ beta → 0 ≤ gamma → gamma < q →
    (∫ x in Set.Ioi (0 : Real),
       Real.exp (-q*x) *
         jointFirstPassageMoment P Y Yleft death beta gamma x true ∂volume) =
      ((Phi q - Phi gamma) / (Phi (q+beta)) / (q-gamma)) -
        d / Phi (q+beta)) := by
  intro beta gamma q hb hg hq
  have hq' : 0 < q := hg.trans_lt hq
  have hqb : 0 < q+beta := add_pos_of_pos_of_nonneg hq' hb
  by_cases h1 : 0 < Phi 1
  · have hpos := unkilledExponentPositiveAllFromPathV1 P Y death Phi hKilled
      hLaplaceLaw d Pi hTriplet h1
    have hLap := killedPotential_laplaceTransform P Y death 0 d Pi Phi hKilled hTriplet
      (by simpa only [sub_zero] using hLaplaceLaw) U hPotential 0 le_rfl
    letI : SigmaFinite Pi :=
      (killedSubordinatorPositiveLevyMeasureV1 0 d Pi Phi hTriplet).sigmaFinite
    letI : SigmaFinite (U 0) := potentialSigmaFiniteOfFiniteLaplaceV1 (U 0) (by
      rw [show (∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂(U 0)) =
        (ENNReal.ofReal (0+Phi 1))⁻¹ by simpa using hLap 1 zero_le_one]
      exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by simpa using h1)))
    have hU : ∀ᵐ v ∂(U 0), 0 ≤ v := by
      rw [ae_iff]
      simp only [not_le]
      change (U 0) (Iio 0) = 0
      exact potentialSupportNonnegative P Y death U hKilled hPotential
    have hPi : ∀ᵐ z ∂Pi, 0 < z := by
      rw [ae_iff]
      simp only [not_lt]
      change Pi (Iic 0) = 0
      exact hTriplet.2.2.1
    have hfin (x : Real) (_ : 0 < x) :=
      unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi hKilled hLaplaceLaw h1 x
    rw [twoMarkIntegratedPassageMomentV1 P Y Yleft death d Pi Phi U hKilled hTriplet
      hLaplaceLaw hLeft hPotential hU hPi q beta gamma hb hg hq hfin,
      hLap (q+beta) hqb.le,zero_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hpos _ hqb).le,
      twoMarkJumpDeficitLIntegralV1 d Pi Phi hTriplet q gamma hg hq]
    simp only [div_eq_mul_inv]
    ring
  · have hz : Phi 1 = 0 := le_antisymm (le_of_not_gt h1)
      (killedLaplaceExponent_nonneg 0 d Pi Phi hTriplet 1 zero_le_one)
    have hzero := (unkilledZeroExponentForcesAllZeroV1 P Y death Phi hKilled
      hLaplaceLaw 1 zero_lt_one hz).2
    rw [hzero (q+beta) hqb.le]
    simp only [div_zero,zero_div,sub_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [zeroExponentJointPassageMomentV1 P Y death Phi hKilled hLaplaceLaw Yleft
      hz x beta gamma hx true,mul_zero]
    rfl
