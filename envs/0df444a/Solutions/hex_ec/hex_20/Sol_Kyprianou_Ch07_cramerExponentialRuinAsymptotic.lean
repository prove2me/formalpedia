-- Prove2me | solution 1 for Kyprianou.Ch07.cramerExponentialRuinAsymptotic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:03:32.027252+00:00
-- url     : https://prove2.me/submissions/9c709e8c-bb03-400f-8c8e-df9ecd643ee1

import Theorems.hex_25.hex_0a.Thm_ladderKillingRatePositiveOfDriftToBotV1
import Theorems.hex_2f.hex_b1.Thm_tiltedResolventLaplaceRightSlopeEqualsExtendedMeanV1
import Theorems.hex_51.hex_22.Thm_exponentialTailTiltingIdentityV1
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_d5.hex_45.Thm_Kyprianou_Ch05_classicalRenewalTheoremV2
import Theorems.hex_ec.hex_48.Thm_Kyprianou_Ch05_potentialRenewalOfPositiveLaplace
import Theorems.hex_c3.hex_63.Thm_actualAscendingLadderPotentialTailEqualsRuinV1
import Theorems.hex_d2.hex_04.Thm_cramerEsscherTiltedActualLadderResolventsV1
import Theorems.hex_f2.hex_b2.Thm_nonlatticeRenewalInfiniteMeanBlackwellV1
import Theorems.hex_bd.hex_67.Thm_forwardExponentialTailFromExtendedBlackwellV1
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory Set
open scoped ENNReal
open MeasureTheory Filter
open scoped NNReal ENNReal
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
    :
    ∃ derivativeAtMinusNu : ENNReal,
      0 < kappa 0 ∧
      0 < derivativeAtMinusNu ∧
      Tendsto
        (fun h : Real => ENNReal.ofReal
          ((kappa (-nu + h) - kappa (-nu)) / h))
        (nhdsWithin (0 : Real) (Set.Ioi 0))
        (nhds derivativeAtMinusNu) ∧
      Tendsto (fun x : Real =>
        Real.exp (nu * x) *
          (P {omega | Kyprianou.Ch05.PassageFinite
            X (fun _ => (⊤ : WithTop NNReal)) x omega}).toReal)
        atTop
        (nhds ((ENNReal.ofReal (kappa 0) /
          (ENNReal.ofReal nu * derivativeAtMinusNu)).toReal)) := by
  classical
  have nonnegativeProbabilityExtendedMeanPositiveOfStrictLaplaceDropV1
      (Q : Measure ℝ) [IsProbabilityMeasure Q] (hSupport : Q (Iio 0) = 0)
      (h : ℝ) (hDrop : (∫ x, Real.exp (-h*x) ∂Q) < 1) :
      0 < ∫⁻ x, ENNReal.ofReal x ∂Q := by
    by_contra hNot
    have hZero : (∫⁻ x, ENNReal.ofReal x ∂Q) = 0 := le_antisymm (le_of_not_gt hNot) bot_le
    have hAe := (lintegral_eq_zero_iff ENNReal.continuous_ofReal.measurable).mp hZero
    have hn : ∀ᵐ x ∂Q, 0 ≤ x := by
      apply ae_iff.mpr
      rw [show {x : ℝ | ¬0 ≤ x} = Iio 0 by ext x; simp]
      exact hSupport
    have hg : (fun x => Real.exp (-h*x)) =ᵐ[Q] fun _ => 1 := by
      filter_upwards [hn,hAe] with x hx hz
      have he : x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hz) hx
      simp [he]
    rw [integral_congr_ae hg] at hDrop
    simpa using hDrop
  
  have nonlatticeRenewalExtendedBlackwellV1
      (A : Measure ℝ) [IsProbabilityMeasure A]
      (hSupport : A (Iio 0) = 0) (hNonLattice : Kyprianou.Ch05.NonLatticeMeasure A)
      (hMean : 0 < ∫⁻ y, ENNReal.ofReal y ∂A) :
      ∀ l : ℝ, 0 < l →
        Tendsto (fun x => ((Kyprianou.Ch05.renewalMeasure A) (Ioc x (x+l))).toReal)
          atTop (𝓝 ((ENNReal.ofReal l / (∫⁻ y, ENNReal.ofReal y ∂A)).toReal)) := by
    intro l hl
    by_cases h : (∫⁻ y, ENNReal.ofReal y ∂A) = ⊤
    · simpa [h] using nonlatticeRenewalInfiniteMeanBlackwellV1 A hSupport hNonLattice h l hl
    · have hnn : ∀ᵐ y ∂A, 0 ≤ y := ae_iff.mpr (by rw [show {x : ℝ | ¬0 ≤ x} = Iio 0 by ext x; simp]; exact hSupport)
      have hi : Integrable (fun y => y) A :=
        ⟨measurable_id.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr h)⟩
      have hμE := ofReal_integral_eq_lintegral_ofReal hi hnn
      have hμ : 0 < ∫ y, y ∂A := ENNReal.ofReal_pos.mp ((show 0 < ENNReal.ofReal (∫ y, y ∂A) by rwa [hμE]))
      rw [← hμE,ENNReal.toReal_div,ENNReal.toReal_ofReal hl.le,ENNReal.toReal_ofReal hμ.le]
      exact (Kyprianou.Ch05.classicalRenewalTheoremV2 A hSupport hi hμ).1 hNonLattice l hl
  
  have hSurv (t : NNReal) :
      (∫ w, if inverseLocalTime Lup t w = ⊤ then (0:ℝ) else 1 ∂P) =
        Real.exp (-(t : ℝ) * kappa 0) := by
    simpa only [neg_zero,zero_mul,Real.exp_zero] using hAscLaplace 0 (by linarith) t
  have hq := ladderKillingRatePositiveOfDriftToBotV1 P F X Lup hX hLocalTime hDriftsDown
    (kappa 0) hSurv
  obtain ⟨U,hUF,hUp,hUtail⟩ := actualAscendingLadderPotentialTailEqualsRuinV1 P X F Lup
    (kappa 0) hX hDriftsDown hLocalTime hSurv hq
  letI : IsFiniteMeasure U := hUF
  obtain ⟨A,hAF,hs,hNL,hZero,hRes⟩ := cramerEsscherTiltedActualLadderResolventsV1
    P X F Lup b sigma2 Pi psi kappa nu hX hTriplet hNoMonotonePaths hDriftsDown hNu
    hMGF hCramer hNonLattice hLocalTime hAscLaplace U hUp hq
  letI : IsProbabilityMeasure A := hAF
  let Ustar := U.withDensity (fun y => ENNReal.ofReal (Real.exp (nu*y)))
  let W (t : ℝ) := if t = 1 then A else Ustar
  letI : IsProbabilityMeasure (W 1) := by simpa only [W,if_pos rfl] using hAF
  have hW (t : ℝ) (ht : 0 < t) : ∃ a : ℝ, 0 < a ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-t*x)) ∂(W 1)) = (ENNReal.ofReal (1+a))⁻¹ ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-t*x)) ∂(W 0)) = (ENNReal.ofReal a)⁻¹ := by
    obtain ⟨ha,h1,h0⟩ := hRes t ht
    exact ⟨_,ha,by simpa [W] using h1,by simpa [W,Ustar] using h0⟩
  have hTilt : Kyprianou.Ch05.renewalMeasure A = Measure.dirac 0 + Ustar := by
    simpa [W] using Kyprianou.Ch05.potentialRenewalOfPositiveLaplace W hW
  have hLap (h : ℝ) (hh : 0 < h) :
      (∫ y, Real.exp (-h*y) ∂A) = (1 + (kappa (-nu+h) - kappa (-nu)))⁻¹ := by
    have hm : Measurable (fun y : ℝ => Real.exp (-h*y)) :=
      (measurable_const.mul measurable_id).exp
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Real.exp_nonneg _) hm.aestronglyMeasurable,
      (hRes h hh).2.1,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by linarith [(hRes h hh).1])]
  let c := ∫⁻ y, ENNReal.ofReal y ∂A
  have hDrop : (∫ y, Real.exp (-nu*y) ∂A) < 1 := by
    rw [hLap nu hNu,neg_add_cancel,hZero,sub_zero]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hc : 0 < c := nonnegativeProbabilityExtendedMeanPositiveOfStrictLaplaceDropV1 A hs nu hDrop
  refine ⟨c,hq,hc,tiltedResolventLaplaceRightSlopeEqualsExtendedMeanV1 A hs kappa (-nu) hLap,?_⟩
  let G (x : ℝ) := (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-nu*(y-x)))
    ∂(Kyprianou.Ch05.renewalMeasure A)).toReal
  have hVFinite (x y : ℝ) : Kyprianou.Ch05.renewalMeasure A (Ioc x y) ≠ ⊤ := by
    rw [hTilt, Measure.add_apply]
    apply ENNReal.add_ne_top.mpr
    refine ⟨measure_ne_top _ _,?_⟩
    rw [show Ustar = U.withDensity (fun y => ENNReal.ofReal (Real.exp (nu*y))) from rfl,
      withDensity_apply _ measurableSet_Ioc]
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp (nu*y)) * U (Ioc x y))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    calc
      _ ≤ ∫⁻ _ in Ioc x y, ENNReal.ofReal (Real.exp (nu*y)) ∂U := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hz.2 hNu.le))
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
  have hG : Tendsto G atTop (𝓝 ((1 / (ENNReal.ofReal nu * c)).toReal)) :=
    forwardExponentialTailFromExtendedBlackwellV1 _ c hc
      hVFinite
      (nonlatticeRenewalExtendedBlackwellV1 A hs hNL hc) nu hNu
  have hSame : ∀ᶠ x : ℝ in atTop, kappa 0 * G x =
      Real.exp (nu*x) *
        (P {omega | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x omega}).toReal := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have he : G x = Real.exp (nu*x) * (U (Ioi x)).toReal := by
      unfold G
      have hn : (Measure.dirac (0:ℝ)).restrict (Ioi x) = 0 := by
        apply Measure.restrict_eq_zero.mpr
        rw [Measure.dirac_apply' _ measurableSet_Ioi,indicator_of_notMem (show (0:ℝ) ∉ Ioi x from hx.not_gt)]
      rw [hTilt,Measure.restrict_add,hn,zero_add,
        show Ustar = U.withDensity (fun y => ENNReal.ofReal (Real.exp (nu*y))) from rfl,
        exponentialTailTiltingIdentityV1,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    rw [he,hUtail x hx,ENNReal.toReal_mul,ENNReal.toReal_ofReal hq.le]
    ring
  have hT := (tendsto_const_nhds (x := kappa 0)).mul hG
  have hLast : kappa 0 * ((1 / (ENNReal.ofReal nu * c)).toReal) =
      (ENNReal.ofReal (kappa 0) / (ENNReal.ofReal nu * c)).toReal := by
    simp only [div_eq_mul_inv,one_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hq.le]
  exact hLast ▸ hT.congr' hSame

