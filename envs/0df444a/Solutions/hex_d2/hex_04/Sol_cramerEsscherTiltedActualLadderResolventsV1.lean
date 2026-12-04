-- Prove2me | solution 1 for cramerEsscherTiltedActualLadderResolventsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:30:10.488626+00:00
-- url     : https://prove2.me/submissions/ead6643e-24c9-4cb4-b871-7ae1a9f6a15f

import Theorems.hex_c3.hex_63.Thm_actualAscendingLadderPotentialTailEqualsRuinV1
import Theorems.hex_e8.hex_ca.Thm_actualSurvivingLadderMarginalsAndLaplaceOnAnySpaceV1
import Theorems.hex_1a.hex_d0.Thm_cramerLadderRootFromCriticalPotentialMomentV1
import Theorems.hex_87.hex_a2.Thm_cramerTiltedResolventsFromScalarSurvivingKernelV1
import Theorems.hex_ec.hex_48.Thm_Kyprianou_Ch05_potentialRenewalOfPositiveLaplace
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_1a.hex_89.Thm_cramerSupremumTailPotentialCriticalMomentClassificationV1
import Theorems.hex_9a.hex_65.Thm_nonlatticeLevyTripletPrecludesLatticeSupremumTailPotentialV1
import Theorems.hex_e0.hex_13.Thm_tiltedRenewalRepresentationInheritsPotentialNonlatticeV1
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Kyprianou.Ch06 Kyprianou.Ch05
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (psi kappa : Real → Real)
    (nu : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet
      P X b sigma2 Pi)
    (hNoMonotonePaths :
      (¬ ∀ᵐ omega ∂P, Monotone (fun t : NNReal => X t omega)) ∧
      (¬ ∀ᵐ omega ∂P, Monotone (fun t : NNReal => -X t omega)))
    (hDriftsDown : ∀ᵐ omega ∂P,
      Tendsto (fun t : NNReal => X t omega) atTop atBot)
    (hNu : 0 < nu)
    (hMGF : ∀ theta : Real, 0 ≤ theta → theta ≤ nu →
      (∫ omega, Real.exp (theta * X 1 omega) ∂P) =
        Real.exp (psi theta))
    (hCramer : psi nu = 0)
    (hNonLattice : Pi Set.univ < ⊤ →
      ∀ delta : Real, 0 < delta →
        0 < Pi {x : Real | ∀ k : Int, x ≠ delta * (k : Real)})
    (hLocalTime : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hAscLaplace : ∀ theta : Real, -nu ≤ theta →
      ∀ t : NNReal,
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∂P) =
        Real.exp (-(t : Real) * kappa theta))

    (U : Measure ℝ) [IsFiniteMeasure U]
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ r : ℝ in Ici 0,
        P {w | let tau := inverseLocalTime Lup r.toNNReal w
          tau ≠ ⊤ ∧ runningMaximum X (tau.untopD 0) w ∈ B} ∂volume)
    (hKilling : 0 < kappa 0) :
    ∃ A : Measure ℝ, IsProbabilityMeasure A ∧
      A (Iio 0) = 0 ∧ Kyprianou.Ch05.NonLatticeMeasure A ∧
      kappa (-nu) = 0 ∧
      (∀ h : ℝ, 0 < h → 0 < kappa (-nu+h) - kappa (-nu) ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-h*y)) ∂A) =
          (ENNReal.ofReal (1 + (kappa (-nu+h) - kappa (-nu))))⁻¹ ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-h*y))
          ∂(U.withDensity (fun y => ENNReal.ofReal (Real.exp (nu*y))))) =
          (ENNReal.ofReal (kappa (-nu+h) - kappa (-nu)))⁻¹) := by
  classical
  have hSurv (r : NNReal) :
      (∫ w, if inverseLocalTime Lup r w = ⊤ then (0:ℝ) else 1 ∂P) =
        Real.exp (-(r : ℝ) * kappa 0) := by
    simpa only [neg_zero,zero_mul,Real.exp_zero] using hAscLaplace 0 (by linarith) r
  obtain ⟨V,_,hV,hVtail⟩ := actualAscendingLadderPotentialTailEqualsRuinV1 P X F Lup (kappa 0)
    hX hDriftsDown hLocalTime hSurv hKilling
  have hUV : U = V := Measure.ext fun B hB => (hU B hB).trans (hV B hB).symm
  have hOne : (∫ w, Real.exp (nu * X 1 w) ∂P) = 1 := by
    simpa only [hCramer, Real.exp_zero] using hMGF nu hNu.le le_rfl
  obtain ⟨K,hK,hKB,hKS,hKL⟩ := actualSurvivingLadderMarginalsAndLaplaceOnAnySpaceV1
    P X F Lup hX hLocalTime kappa (-nu) hAscLaplace
  have hUK (B : Set ℝ) (hB : MeasurableSet B) : U B = ∫⁻ r in Ici (0:ℝ), K r B ∂volume := by
    rw [hU B hB]
    exact lintegral_congr (fun r => (hKB r B hB).symm)
  have hSuppU : U (Iio 0) = 0 := by
    rw [hUK _ measurableSet_Iio]
    simp_rw [hKS]; simp
  have hTail : ∀ x : ℝ, 0 ≤ x → P {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} =
      ENNReal.ofReal (kappa 0) * U (Ioi x) := by simpa only [hUV] using hVtail
  obtain ⟨hf,hi⟩ := cramerSupremumTailPotentialCriticalMomentClassificationV1 P X hX hDriftsDown
    nu hNu hOne U hSuppU (kappa 0) hKilling hTail
  obtain ⟨hroot,hp⟩ := cramerLadderRootFromCriticalPotentialMomentV1 K hK U hUK kappa (-nu) hf hi hKL
  obtain ⟨A,hAF,hs,hRes⟩ := cramerTiltedResolventsFromScalarSurvivingKernelV1 K hK U hUK nu kappa hroot hp
    (fun r _ => hKS r) hKL
  letI : IsProbabilityMeasure A := hAF
  let Ustar := U.withDensity (fun y => ENNReal.ofReal (Real.exp (nu*y)))
  let W (t : ℝ) := if t = 1 then A else Ustar
  letI : IsProbabilityMeasure (W 1) := by simpa only [W,if_pos rfl] using hAF
  have hW (t : ℝ) (ht : 0 < t) : ∃ a : ℝ, 0 < a ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-t*x)) ∂(W 1)) = (ENNReal.ofReal (1+a))⁻¹ ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-t*x)) ∂(W 0)) = (ENNReal.ofReal a)⁻¹ := by
    obtain ⟨h1,h0⟩ := hRes t ht
    exact ⟨_,hp t ht,by simpa [W] using h1,by simpa [W,Ustar] using h0⟩
  have hTilt : Kyprianou.Ch05.renewalMeasure A = Measure.dirac 0 + Ustar := by
    simpa [W] using Kyprianou.Ch05.potentialRenewalOfPositiveLaplace W hW
  have hNLU := nonlatticeLevyTripletPrecludesLatticeSupremumTailPotentialV1 P X hX b sigma2 Pi
    hTriplet hNonLattice hNoMonotonePaths hDriftsDown nu hNu hOne U (kappa 0) hKilling hTail
  have hNLA := tiltedRenewalRepresentationInheritsPotentialNonlatticeV1 U hNLU nu A hs hTilt
  refine ⟨A,hAF,hs,hNLA,hroot,?_⟩
  intro h hh
  simpa only [hroot,sub_zero] using And.intro (hp h hh) (hRes h hh)
