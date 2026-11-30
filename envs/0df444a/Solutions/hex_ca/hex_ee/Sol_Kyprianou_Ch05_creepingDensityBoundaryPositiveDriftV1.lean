-- Prove2me | solution 1 for Kyprianou.Ch05.creepingDensityBoundaryPositiveDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:30:14.54894+00:00
-- url     : https://prove2.me/submissions/a3725921-6d1b-4187-8fa4-9beb1b01d660

import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_50.hex_89.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoPositiveDriftV1
import Theorems.hex_6b.hex_2b.Thm_Kyprianou_Ch05_killedPotentialRestrictedPositiveOfStrictMonoV1
import Theorems.hex_e7.hex_2f.Thm_Kyprianou_Ch05_creepingProbabilityOccupationMeasurePositiveDriftV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Theorems.hex_a5.hex_78.Thm_Kyprianou_Ch05_creepingMeasureBoundFromDensityV1
import Theorems.hex_bf.hex_3b.Thm_Kyprianou_Ch05_killedLaplaceExponentDriftLowerBoundV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_7d.hex_ce.Thm_Kyprianou_Ch05_potentialSigmaFiniteOfFiniteLaplaceV1
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_0e.hex_cc.Thm_Kyprianou_Ch05_creepingPassagePartitionGeneralV1
import Theorems.hex_62.hex_43.Thm_Kyprianou_Ch05_killedPassageMassBalancePositiveDriftV1
import Theorems.hex_b0.hex_7e.Thm_Kyprianou_Ch05_creepingNearOneFromMassBalanceV1
import Theorems.hex_25.hex_c1.Thm_Kyprianou_Ch05_creepingMarkovSandwichPositiveDriftV1
import Theorems.hex_ed.hex_ce.Thm_Kyprianou_Ch05_creepingProbabilityZeroPositiveDriftV1
import Theorems.hex_4d.hex_5b.Thm_Kyprianou_Ch05_creepingContinuousFromNearOneV1
import Theorems.hex_69.hex_eb.Thm_Kyprianou_Ch05_creepingPositiveFromNearOneV1
import Theorems.hex_60.hex_2a.Thm_Kyprianou_Ch05_killedPotentialPositiveHalflineNonzeroPositiveDriftV1
import Theorems.hex_d8.hex_ff.Thm_Kyprianou_Ch05_creepingProbabilityPositivePartMeasurableV1
import Theorems.hex_f2.hex_2f.Thm_Kyprianou_Ch05_creepingDensityBoundaryFromMeasureIdentityV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y Yleft : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (eta d : ℝ)
    (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hd : 0 < d)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 0 < u x) ∧
      (U 0).restrict (Ioi 0) = ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal (u x)) ∧
      (∀ x : ℝ, 0 < x → creepingProbability P Y death x = d * u x) ∧
      Tendsto u (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (1/d))  := by
  let p := creepingProbability P Y death
  have hs := killedSubordinatorStrictMonoPositiveDriftV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hd
  have hr := killedPotentialRestrictedPositiveOfStrictMonoV1 P Y death eta hKilled
    hs U hPotential
  have hId := creepingProbabilityOccupationMeasurePositiveDriftV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hd U hPotential
  have hRange (x : ℝ) := creepingProbabilityRangeV1 P Y death x
  have hdom := creepingMeasureBoundFromDensityV1 p ((U 0).restrict (Ioi 0)) d hd
    (fun x _ => (hRange x).2) hId
  rw [hr] at hdom
  have hSupp : U 0 (Iic 0) = 0 := by
    rw [← hr,Measure.restrict_apply measurableSet_Iic]
    have he : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by
      ext z
      simp only [mem_inter_iff,mem_Iic,mem_Ioi,mem_empty_iff_false,iff_false]
      exact fun h => (not_lt_of_ge h.1) h.2
    rw [he,measure_empty]
  have hp : 0 < Phi 1 := by
    have h := killedLaplaceExponentDriftLowerBoundV1 eta d Pi Phi hTriplet 1 (by norm_num)
    exact (add_pos_of_nonneg_of_pos hTriplet.1 (mul_pos hd zero_lt_one)).trans_le h
  have hfin : (∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂U 0) < ⊤ := by
    have h := killedPotential_laplaceTransform P Y death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw U hPotential 0 le_rfl 1 (by norm_num)
    have he : (∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂U 0) =
        (ENNReal.ofReal (Phi 1))⁻¹ := by simpa using h
    rw [he]
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hp)
  letI : SigmaFinite (U 0) := potentialSigmaFiniteOfFiniteLaplaceV1 (U 0) hfin
  letI : SigmaFinite Pi :=
    (killedSubordinatorPositiveLevyMeasureV1 eta d Pi Phi hTriplet).sigmaFinite
  have hBal (x : ℝ) (hx : 0 < x) : ENNReal.ofReal (p x) +
      jumpPotentialKernel (U 0) Pi x (Ioi 0) (Icc 0 x) +
      ENNReal.ofReal eta * U 0 (Iic x) = 1 := by
    dsimp [p]
    rw [creepingPassagePartitionGeneralV1 P Y Yleft death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw hLeft U hPotential x hx]
    exact killedPassageMassBalancePositiveDriftV1 P Y death eta d Pi Phi hKilled
      hTriplet hLaplaceLaw hd U hPotential x hx.le
  have hLim := creepingNearOneFromMassBalanceV1 p (U 0) Pi d eta hd hTriplet.1
    (fun x _ => hRange x) hdom hSupp hTriplet.2.2.1 hTriplet.2.2.2.1 hBal
  have hM := creepingMarkovSandwichPositiveDriftV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hd
  have h0 := creepingProbabilityZeroPositiveDriftV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hd
  have hCont := creepingContinuousFromNearOneV1 p h0 (fun x _ => hRange x) hM hLim
  have hPos := creepingPositiveFromNearOneV1 p h0 (fun a b ha hb => (hM a b ha hb).1) hLim
  have hV := killedPotentialPositiveHalflineNonzeroPositiveDriftV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hd U hPotential
  have hMeas := creepingProbabilityPositivePartMeasurableV1 P Y death eta hKilled
  exact (creepingDensityBoundaryFromMeasureIdentityV1 p ((U 0).restrict (Ioi 0)) d
    hV (fun x _ => (hRange x).1) hMeas
    (fun _ => ⟨hCont.mono Ioi_subset_Ici_self,fun x hx => hPos x hx.le,hLim⟩) hId).2 hd
