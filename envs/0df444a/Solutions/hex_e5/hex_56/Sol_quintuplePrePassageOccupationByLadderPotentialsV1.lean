-- Prove2me | solution 1 for quintuplePrePassageOccupationByLadderPotentialsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:06:00.245956+00:00
-- url     : https://prove2.me/submissions/5aacea30-c946-4294-a060-66e3f83720f2

import Theorems.hex_80.hex_ba.Thm_actualLadderPotentialRealLaplaceOnAnySpaceV1
import Mathlib
import Theorems.hex_f5.hex_55.Thm_Kyprianou_Ch06_WorkerC_measurableInverseJoint
import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Theorems.hex_64.hex_e1.Thm_integratedKilledSemigroupTestLaplaceV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_8d.hex_94.Thm_normalizedLadderBoundaryDeterminesTimeProductV1
import Theorems.hex_bf.hex_89.Thm_ratioLaplaceLawEqualsNormalisedDiscountedBivariatePotentialV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
import Theorems.hex_5b.hex_e3.Thm_removePositiveExponentialDiscountByMonotoneLIntegralV1
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
import Theorems.hex_0d.hex_fd.Thm_strictPrefixCoordinatesAtIndependentLevyHorizonV1
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Theorems.hex_0c.hex_46.Thm_Kyprianou_Ch06_closedEntranceZeroOneWithoutCompleteness
import Theorems.hex_24.hex_ee.Thm_actualMarkedInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Theorems.hex_46.hex_f8.Thm_continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_1b.hex_8b.Thm_actualLadderExponentTransportUnderClockScaleV1
import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open MeasureTheory Filter Set ProbabilityTheory Classical Kyprianou.Ch06 Kyprianou.Ch07
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private theorem independentPairPushforwardAndLIntegralV1
    {Omega A B : Type} [MeasurableSpace Omega] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Omega → A) (Y : Omega → B)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hInd : ∀ (S : Set A) (T : Set B), MeasurableSet S → MeasurableSet T →
      P {w | X w ∈ S ∧ Y w ∈ T} = P {w | X w ∈ S} * P {w | Y w ∈ T}) :
    Measure.map (fun w => (X w,Y w)) P = (P.map X).prod (P.map Y) ∧
    ∀ (f : A × B → ENNReal), Measurable f →
      (∫⁻ w, f (X w,Y w) ∂P) = ∫⁻ z, f z ∂((P.map X).prod (P.map Y)) := by
  have hXF : IsFiniteMeasure (P.map X) := ⟨(Measure.map_apply_of_aemeasurable hX MeasurableSet.univ).trans_lt (measure_lt_top P _)⟩
  have hYF : IsFiniteMeasure (P.map Y) := ⟨(Measure.map_apply_of_aemeasurable hY MeasurableSet.univ).trans_lt (measure_lt_top P _)⟩
  have hMap : Measure.map (fun w => (X w,Y w)) P = (P.map X).prod (P.map Y) := by
    symm
    apply Measure.prod_eq
    intro S T hS hT
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hY) (hS.prod hT),
      Measure.map_apply_of_aemeasurable hX hS,Measure.map_apply_of_aemeasurable hY hT]
    exact hInd S T hS hT
  refine ⟨hMap,?_⟩
  intro f hf
  rw [← hMap,lintegral_map' hf.aemeasurable (hX.prodMk hY)]

private theorem normalizedWienerHopfEpochRealPairsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : ℝ)
    (psi : ℝ → ℂ) (kappa kappaHat : ℂ → ℂ → ℂ)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : ℝ))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal) (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ (∀ i : Fin m, X (times i) w ∈ A i)} =
        P {w | e w ∈ B} * P {w | ∀ i : Fin m, X (times i) w ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (hKappa : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b))
    (hKappaHat : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappaHat a b))
    (hHol : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappa a) {b : ℂ | 0 < b.re})
    (hHolHat : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappaHat a) {b : ℂ | 0 < b.re})
    (hCon : ContinuousOn (fun ab : ℂ × ℂ => kappa ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hConHat : ContinuousOn (fun ab : ℂ × ℂ => kappaHat ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hNonzero : ∃ theta : ℝ, psi theta ≠ 0)
    (hBoundary : ∀ theta : ℝ,
      kappa 0 (-Complex.I * (↑theta : ℂ)) * kappaHat 0 (Complex.I * (↑theta : ℂ)) = psi theta) :
    let high (w : Omega) := runningMaximum X (e w) w
    let G (w : Omega) := lastEpochAtRunningMaximum X (e w) w
    let A (w : Omega) : ℝ × ℝ := ((G w : ℝ),high w)
    let B (w : Omega) : ℝ × ℝ := (((e w - G w : NNReal) : ℝ),high w - X (e w) w)
    let mu := P.map A
    let nu := P.map B
    AEMeasurable A P ∧ AEMeasurable B P ∧
      (∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧ (∀ᵐ z ∂nu, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧
      P.map (fun w => (A w,B w)) = mu.prod nu ∧
      (∀ q : ℝ, 0 < q → kappa (↑q : ℂ) 0 * kappaHat (↑q : ℂ) 0 = (↑q : ℂ)) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        kappa (↑(p+a) : ℂ) (↑b : ℂ) ≠ 0 ∧
        kappaHat (↑(p+a) : ℂ) (↑b : ℂ) ≠ 0 ∧
        (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂mu) =
          kappa (↑p : ℂ) 0 / kappa (↑(p+a) : ℂ) (↑b : ℂ) ∧
        (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂nu) =
          kappaHat (↑p : ℂ) 0 / kappaHat (↑(p+a) : ℂ) (↑b : ℂ)) := by
  classical
  dsimp only
  let high (w : Omega) := runningMaximum X (e w) w
  let Gc (w : Omega) : NNReal := sSup {r : NNReal | r ≤ e w ∧
    ∀ eps : ℝ, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
      |(u : ℝ) - (r : ℝ)| < eps ∧ high w - eps < X u w}
  let G (w : Omega) := lastEpochAtRunningMaximum X (e w) w
  let A (w : Omega) : ℝ × ℝ := ((G w : ℝ),high w)
  let B (w : Omega) : ℝ × ℝ := (((e w - G w : NNReal) : ℝ),high w-X (e w) w)
  let Ac (w : Omega) : NNReal × ℝ := (Gc w,high w)
  let Bc (w : Omega) : NNReal × ℝ := (e w-Gc w,X (e w) w-high w)
  have hUp : ∀ (alpha beta : ℂ), 0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime Lup t w
        if tau = ⊤ then (0 : ℂ) else Complex.exp
          (-alpha * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            beta * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * kappa alpha beta) := by
    intro a b ha hb r
    convert hKappa a b ha hb r using 1
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ring
  have hDown : ∀ (alpha beta : ℂ), 0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime Ldown t w
        if tau = ⊤ then (0 : ℂ) else Complex.exp
          (-alpha * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            beta * (↑(runningMaximum (fun s w => -X s w) (tau.untopD 0) w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * kappaHat alpha beta) := by
    intro a b ha hb r
    convert hKappaHat a b ha hb r using 1
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ring
  obtain ⟨hAc,hBc,_,hEpoch,_,hI,hII,hIII⟩ :=
    Kyprianou.Ch06.wienerHopfFactorisationAllFourPartsV2 P X F Lup Ldown e p psi kappa kappaHat
      hp hX hNonCompound hLup hLdown hExpMeas hExp hInd hPsi hUp hDown hHol hHolHat hCon hConHat
  have hGE : Gc =ᵐ[P] G := by
    filter_upwards [hEpoch] with w hw
    exact hw.2.2.1
  let cA (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),z.2)
  let cB (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),-z.2)
  have hcA : Measurable cA :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  have hcB : Measurable cB :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd.neg
  have hEA : cA ∘ Ac =ᵐ[P] A := by
    filter_upwards [hGE] with w hw
    simp [cA,Ac,A,hw]
  have hEB : cB ∘ Bc =ᵐ[P] B := by
    filter_upwards [hGE] with w hw
    simp [cB,Bc,B,hw]
  have hAm : AEMeasurable A P := (hcA.comp_aemeasurable hAc).congr hEA
  have hBm : AEMeasurable B P := (hcB.comp_aemeasurable hBc).congr hEB
  have hBd : ∀ᵐ w ∂P, 0 ≤ high w ∧ X (e w) w ≤ high w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hz hx
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hx u).1) (fun u => by
        rcases (hx u).2 with h | h
        · subst u; exact ⟨X 0 w,by simp⟩
        · exact h) (e w)
    have hBound : BddAbove ((fun u => X u w) '' Icc 0 (e w)) :=
      ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    constructor
    · rw [← hz]
      exact le_csSup hBound ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    · exact le_csSup hBound ⟨e w,⟨zero_le,le_rfl⟩,rfl⟩
  have hPos (Z : Omega → ℝ × ℝ) (hZ : AEMeasurable Z P)
      (hwp : ∀ᵐ w ∂P, 0 ≤ (Z w).1 ∧ 0 ≤ (Z w).2) :
      ∀ᵐ z ∂P.map Z, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    rw [ae_iff]
    have hS : MeasurableSet {z : ℝ × ℝ | ¬(0 ≤ z.1 ∧ 0 ≤ z.2)} :=
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)).compl
    rw [Measure.map_apply_of_aemeasurable hZ hS]
    exact ae_iff.mp hwp
  have hProd : Measure.map (fun w => (A w,B w)) P = (P.map A).prod (P.map B) := by
    apply (independentPairPushforwardAndLIntegralV1 P A B hAm hBm ?_).1
    intro S T hS hT
    have hr := hI.2.2.1 (cA ⁻¹' S) (cB ⁻¹' T) (hcA hS) (hcB hT)
    have h1 : {w | Ac w ∈ cA ⁻¹' S} =ᵐ[P] {w | A w ∈ S} := by
      filter_upwards [hEA] with w hw
      change ((cA ∘ Ac) w ∈ S) = (A w ∈ S)
      rw [hw]
    have h2 : {w | Bc w ∈ cB ⁻¹' T} =ᵐ[P] {w | B w ∈ T} := by
      filter_upwards [hEB] with w hw
      change ((cB ∘ Bc) w ∈ T) = (B w ∈ T)
      rw [hw]
    have h3 := h1.inter h2
    change P ({w | Ac w ∈ cA ⁻¹' S} ∩ {w | Bc w ∈ cB ⁻¹' T}) = _ at hr
    rw [measure_congr h3,measure_congr h1,measure_congr h2] at hr
    exact hr
  obtain ⟨c₁,c₂,_,_,_,_,hTime,hBound⟩ := hIII
  have hTimeExact := (normalizedLadderBoundaryDeterminesTimeProductV1 psi
    (fun theta => kappa 0 (-Complex.I * (↑theta : ℂ)))
    (fun theta => kappaHat 0 (Complex.I * (↑theta : ℂ)))
    (fun q => kappa (↑q : ℂ) 0) (fun q => kappaHat (↑q : ℂ) 0)
    c₁ c₂ hNonzero hBoundary hBound hTime).2
  refine ⟨hAm,hBm,hPos A hAm ?_,hPos B hBm ?_,hProd,hTimeExact,?_⟩
  · filter_upwards [hBd] with w hw
    exact ⟨by positivity,hw.1⟩
  · filter_upwards [hBd] with w hw
    exact ⟨by positivity,sub_nonneg.mpr hw.2⟩
  · intro a b ha hb
    obtain ⟨hn₁,hn₂,hu,hd⟩ := hII (↑a : ℂ) (↑b : ℂ) (by simpa using ha) (by simpa using hb)
    have hm : Measurable (fun z : ℝ × ℝ =>
        Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ))) := by fun_prop
    refine ⟨by simpa only [Complex.ofReal_add] using hn₁,by simpa only [Complex.ofReal_add] using hn₂,?_,?_⟩
    · rw [integral_map hAm hm.aestronglyMeasurable]
      rw [show (↑(p+a) : ℂ) = (↑p : ℂ) + (↑a : ℂ) from Complex.ofReal_add p a]
      rw [← hu]
      apply integral_congr_ae
      filter_upwards [hGE] with w hw
      change Complex.exp (-(↑a : ℂ)*(↑(G w : ℝ) : ℂ)-(↑b : ℂ)*(↑(high w) : ℂ)) =
        Complex.exp (-(↑a : ℂ)*(↑(Gc w : ℝ) : ℂ)-(↑b : ℂ)*(↑(high w) : ℂ))
      rw [hw]
    · rw [integral_map hBm hm.aestronglyMeasurable]
      rw [show (↑(p+a) : ℂ) = (↑p : ℂ) + (↑a : ℂ) from Complex.ofReal_add p a]
      rw [← hd]
      apply integral_congr_ae
      filter_upwards [hGE] with w hw
      simp only [B,← hw,Complex.ofReal_sub]
      congr 1; ring

private theorem complexRatioIdentifiesNormalisedDiscountedPotentialV1
    (mu U : Measure (ℝ × ℝ)) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (q : ℝ) (hq : 0 < q)
    (kappa : ℂ → ℂ → ℂ)
    (hReal : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      let k := kappa (↑a : ℂ) (↑b : ℂ)
      k = (↑k.re : ℂ) ∧ 0 ≤ k.re)
    (hNZ : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → kappa (↑(q+a) : ℂ) (↑b : ℂ) ≠ 0)
    (hU : ∀ a b : ℝ, 0 < a → 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) =
        (ENNReal.ofReal (kappa (↑a : ℂ) (↑b : ℂ)).re)⁻¹)
    (hRatio : ∀ a b : ℝ, 0 < a → 0 < b →
      (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂mu) =
        kappa (↑q : ℂ) 0 / kappa (↑(q+a) : ℂ) (↑b : ℂ)) :
    mu = ENNReal.ofReal (kappa (↑q : ℂ) 0).re •
      U.withDensity (fun z => ENNReal.ofReal (Real.exp (-q*z.1))) := by
  let k (a b : ℝ) := (kappa (↑a : ℂ) (↑b : ℂ)).re
  have hPos (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < k (q+a) b := by
    obtain ⟨hR,hN⟩ := hReal (q+a) b (add_nonneg hq.le ha) hb
    refine lt_of_le_of_ne hN ?_
    intro he
    have he' : (kappa (↑(q+a) : ℂ) (↑b : ℂ)).re = 0 := he.symm
    exact hNZ a b ha hb (hR.trans (by rw [he',Complex.ofReal_zero]))
  have hqPos : 0 < k q 0 := by simpa using hPos 0 0 (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  change mu = ENNReal.ofReal (k q 0) • U.withDensity _
  apply ratioLaplaceLawEqualsNormalisedDiscountedBivariatePotentialV1 mu U hmu q hq k hqPos hU
  intro a b ha hb
  let f (z : ℝ × ℝ) := Real.exp (-a*z.1-b*z.2)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hf0 : ∀ᵐ z ∂mu, 0 ≤ f z := Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hfI : Integrable f mu := by
    apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    filter_upwards [hmu] with z hz
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    linarith [mul_nonneg ha.le hz.1,mul_nonneg hb.le hz.2]
  have hCast : (∫ z, (↑(f z) : ℂ) ∂mu) =
      ∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂mu := by
    apply integral_congr_ae
    filter_upwards [] with z
    unfold f
    rw [Complex.ofReal_exp]
    push_cast
    ring
  rw [hRatio a b ha hb,integral_complex_ofReal] at hCast
  have hn : kappa (↑q : ℂ) 0 = (↑(k q 0) : ℂ) := by
    simpa [k] using (hReal q 0 hq.le (le_refl (0 : ℝ))).1
  have hd : kappa (↑(q+a) : ℂ) (↑b : ℂ) = (↑(k (q+a) b) : ℂ) :=
    (hReal (q+a) b (add_nonneg hq.le ha.le) hb.le).1
  rw [hn,hd,← Complex.ofReal_div] at hCast
  have hR : (∫ z, f z ∂mu) = k q 0 / k (q+a) b := Complex.ofReal_injective hCast
  change (∫⁻ z, ENNReal.ofReal (f z) ∂mu) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hfI hf0,hR,
    ENNReal.ofReal_div_of_pos (hPos a b ha.le hb.le),div_eq_mul_inv]


private theorem productOfNormalisedDiscountedPotentialsV1
    (U V : Measure (ℝ × ℝ)) [SFinite V] (p : ℝ) (a b : ENNReal) :
    (a • U.withDensity (fun z => ENNReal.ofReal (Real.exp (-p*z.1)))).prod
      (b • V.withDensity (fun z => ENNReal.ofReal (Real.exp (-p*z.1)))) =
    (a*b) • (U.prod V).withDensity (fun z =>
      ENNReal.ofReal (Real.exp (-p*(z.1.1+z.2.1)))) := by
  let f (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-p*z.1))
  let g (z : (ℝ × ℝ) × (ℝ × ℝ)) := ENNReal.ofReal (Real.exp (-p*(z.1.1+z.2.1)))
  have hm : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  change (a • U.withDensity f).prod (b • V.withDensity f) =
    (a*b) • (U.prod V).withDensity g
  rw [← withDensity_smul a hm, ← withDensity_smul b hm,
    prod_withDensity (hm.const_smul a) (hm.const_smul b), ← withDensity_smul (a*b) hg]
  congr 1
  funext z
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    (a * f z.1) * (b * f z.2) = a*b*(f z.1*f z.2) := by ac_rfl
    _ = (a*b)*g z := by
      congr 1
      dsimp only [f,g]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring

private theorem normalizedDiscountedRewardFromEpochRatiosV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (A B : Omega → ℝ × ℝ) (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hApos : ∀ᵐ z ∂P.map A, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hBpos : ∀ᵐ z ∂P.map B, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hProd : P.map (fun w => (A w,B w)) = (P.map A).prod (P.map B))
    (U V : Measure (ℝ × ℝ)) [SFinite V]
    (q : ℝ) (hq : 0 < q) (kappa kappaHat : ℂ → ℂ → ℂ)
    (hReal : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (kappa (↑a : ℂ) (↑b : ℂ) = (↑((kappa (↑a : ℂ) (↑b : ℂ)).re) : ℂ) ∧
        0 ≤ (kappa (↑a : ℂ) (↑b : ℂ)).re) ∧
      (kappaHat (↑a : ℂ) (↑b : ℂ) = (↑((kappaHat (↑a : ℂ) (↑b : ℂ)).re) : ℂ) ∧
        0 ≤ (kappaHat (↑a : ℂ) (↑b : ℂ)).re))
    (hULap : ∀ a b : ℝ, 0 < a → 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) =
        (ENNReal.ofReal (kappa (↑a : ℂ) (↑b : ℂ)).re)⁻¹)
    (hVLap : ∀ a b : ℝ, 0 < a → 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂V) =
        (ENNReal.ofReal (kappaHat (↑a : ℂ) (↑b : ℂ)).re)⁻¹)
    (hNorm : kappa (↑q : ℂ) 0 * kappaHat (↑q : ℂ) 0 = (↑q : ℂ))
    (hRatio : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      kappa (↑(q+a) : ℂ) (↑b : ℂ) ≠ 0 ∧ kappaHat (↑(q+a) : ℂ) (↑b : ℂ) ≠ 0 ∧
      (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂P.map A) =
        kappa (↑q : ℂ) 0 / kappa (↑(q+a) : ℂ) (↑b : ℂ) ∧
      (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂P.map B) =
        kappaHat (↑q : ℂ) 0 / kappaHat (↑(q+a) : ℂ) (↑b : ℂ)) :
    ∀ (f : (ℝ × ℝ) × (ℝ × ℝ) → ENNReal), Measurable f →
      (∫⁻ w, f (A w,B w) ∂P) =
        ENNReal.ofReal q * (∫⁻ z, ENNReal.ofReal
          (Real.exp (-q * (z.1.1+z.2.1))) * f z ∂(U.prod V)) := by
  have hAF : IsFiniteMeasure (P.map A) :=
    ⟨(Measure.map_apply_of_aemeasurable hA MeasurableSet.univ).trans_lt (measure_lt_top P _)⟩
  have hBF : IsFiniteMeasure (P.map B) :=
    ⟨(Measure.map_apply_of_aemeasurable hB MeasurableSet.univ).trans_lt (measure_lt_top P _)⟩
  let u := (kappa (↑q : ℂ) 0).re
  let v := (kappaHat (↑q : ℂ) 0).re
  have hR0 := hReal q 0 hq.le (le_refl 0)
  have hu : kappa (↑q : ℂ) 0 = (↑u : ℂ) := by simpa only [Complex.ofReal_zero] using hR0.1.1
  have hv : kappaHat (↑q : ℂ) 0 = (↑v : ℂ) := by simpa only [Complex.ofReal_zero] using hR0.2.1
  have hu0 : 0 ≤ u := by simpa only [Complex.ofReal_zero] using hR0.1.2
  have huv : u*v = q := Complex.ofReal_injective (by rw [Complex.ofReal_mul,← hu,← hv,hNorm])
  have haT := complexRatioIdentifiesNormalisedDiscountedPotentialV1 (P.map A) U hApos q hq kappa
    (fun a b ha hb => (hReal a b ha hb).1) (fun a b ha hb => (hRatio a b ha hb).1) hULap
    (fun a b ha hb => (hRatio a b ha.le hb.le).2.2.1)
  have hbT := complexRatioIdentifiesNormalisedDiscountedPotentialV1 (P.map B) V hBpos q hq kappaHat
    (fun a b ha hb => (hReal a b ha hb).2) (fun a b ha hb => (hRatio a b ha hb).2.1) hVLap
    (fun a b ha hb => (hRatio a b ha.le hb.le).2.2.2)
  let W (z : (ℝ × ℝ) × (ℝ × ℝ)) := ENNReal.ofReal (Real.exp (-q * (z.1.1+z.2.1)))
  have hW : Measurable W := by dsimp only [W]; fun_prop
  have he : (P.map A).prod (P.map B) = ENNReal.ofReal q • (U.prod V).withDensity W := by
    rw [haT,hbT,productOfNormalisedDiscountedPotentialsV1 U V q]
    change (ENNReal.ofReal u * ENNReal.ofReal v) • (U.prod V).withDensity W = _
    rw [← ENNReal.ofReal_mul hu0,huv]
  intro f hf
  rw [← lintegral_map' hf.aemeasurable (hA.prodMk hB),hProd,he,lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hW hf]
  rfl

private theorem sigmaFiniteBivariatePotentialOfFiniteExponentialTiltV1
    (U : Measure (ℝ × ℝ)) (p : ℝ)
    (hFin : (∫⁻ z, ENNReal.ofReal (Real.exp (-p*z.1)) ∂U) < ⊤) :
    SigmaFinite U := by
  let f (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-p*z.1))
  have hm : Measurable f := by fun_prop
  have hn (z : ℝ × ℝ) : f z ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have ht (z : ℝ × ℝ) : f z ≠ ⊤ := ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (U.withDensity f) := ⟨by
    rw [withDensity_apply f MeasurableSet.univ,Measure.restrict_univ]
    exact hFin⟩
  rw [← withDensity_inv_same (μ := U) hm (Filter.Eventually.of_forall hn)
    (Filter.Eventually.of_forall ht)]
  exact SigmaFinite.withDensity_of_ne_top' (fun z => ENNReal.inv_ne_top.mpr (hn z))

private theorem normalisedActualLadderRewardAtIndependentExponentialHorizonV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (U₀ V₀ : Measure (NNReal × ℝ))
    (e : Omega → NNReal) (p : ℝ)
    (psi : ℝ → ℂ) (kappa kappaHat : ℂ → ℂ → ℂ)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : ℝ))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal) (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ (∀ i : Fin m, X (times i) w ∈ A i)} =
        P {w | e w ∈ B} * P {w | ∀ i : Fin m, X (times i) w ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (hKappa : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b))
    (hKappaHat : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappaHat a b))
    (hHol : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappa a) {b : ℂ | 0 < b.re})
    (hHolHat : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappaHat a) {b : ℂ | 0 < b.re})
    (hCon : ContinuousOn (fun ab : ℂ × ℂ => kappa ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hConHat : ContinuousOn (fun ab : ℂ × ℂ => kappaHat ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hBoundary : ∀ theta : ℝ,
      kappa 0 (-Complex.I * (↑theta : ℂ)) * kappaHat 0 (Complex.I * (↑theta : ℂ)) = psi theta)
    (hU₀ : ∀ C : Set (NNReal × ℝ), MeasurableSet C →
      U₀ C = ∫⁻ r : ℝ in Ici 0, P {w | let t := inverseLocalTime Lup r.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ C} ∂volume)
    (hV₀ : ∀ C : Set (NNReal × ℝ), MeasurableSet C →
      V₀ C = ∫⁻ r : ℝ in Ici 0, P {w | let t := inverseLocalTime Ldown r.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum (fun s w => -X s w) (t.untopD 0) w) ∈ C} ∂volume) :
    let high (w : Omega) := runningMaximum X (e w) w
    let G (w : Omega) := lastEpochAtRunningMaximum X (e w) w
    let A (w : Omega) : ℝ × ℝ := ((G w : ℝ),high w)
    let B (w : Omega) : ℝ × ℝ := (((e w - G w : NNReal) : ℝ),high w-X (e w) w)
    let cast (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),z.2)
    AEMeasurable A P ∧ AEMeasurable B P ∧
      SigmaFinite (U₀.map cast) ∧ SigmaFinite (V₀.map cast) ∧
      ∀ (f : (ℝ × ℝ) × (ℝ × ℝ) → ENNReal), Measurable f →
        (∫⁻ w, f (A w,B w) ∂P) =
          ENNReal.ofReal p * (∫⁻ z, ENNReal.ofReal (Real.exp (-p*(z.1.1+z.2.1))) * f z
            ∂((U₀.map cast).prod (V₀.map cast))) := by
  classical
  dsimp only
  let A (w : Omega) : ℝ × ℝ := ((lastEpochAtRunningMaximum X (e w) w : ℝ),runningMaximum X (e w) w)
  let B (w : Omega) : ℝ × ℝ := (((e w - lastEpochAtRunningMaximum X (e w) w : NNReal) : ℝ),
    runningMaximum X (e w) w - X (e w) w)
  let cast (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),z.2)
  let U := Measure.map cast U₀
  let V := Measure.map cast V₀
  have hUX : ∀ t, Measurable (Lup t) := fun t => (hLup.2.2.1 t).mono (hLup.1.2 t) le_rfl
  have hDX : ∀ t, Measurable (Ldown t) := fun t => (hLdown.2.2.1 t).mono (hLdown.1.2 t) le_rfl
  have hUM := hLup.2.2.2.1.mono (fun _ hw => hw.2.1)
  have hDM := hLdown.2.2.2.1.mono (fun _ hw => hw.2.1)
  have hUL := actualLadderPotentialRealLaplaceOnAnySpaceV1 P X Lup U₀ hX hUX hUM hU₀ kappa hKappa
  have hVL := actualLadderPotentialRealLaplaceOnAnySpaceV1 P (fun s w => -X s w)
    Ldown V₀ (Kyprianou.Ch07.realLevyProcessNegation P X hX) hDX hDM hV₀ kappaHat hKappaHat
  have knz := noncompoundCharacteristicExponentNotZeroV1 P X hX hNonCompound psi hPsi
  obtain ⟨hA,hB,hApos,hBpos,hProd,hNorm,hRatio⟩ :=
    normalizedWienerHopfEpochRealPairsV1 P X F Lup Ldown e p psi kappa kappaHat hp hX hNonCompound
      hLup hLdown hExpMeas hExp hInd hPsi hKappa hKappaHat hHol hHolHat hCon hConHat knz hBoundary
  have hVpos : 0 < (kappaHat (↑p : ℂ) 0).re := by
    have hRegular := hVL p 0 hp.le (le_refl 0)
    have hR : kappaHat (↑p : ℂ) 0 = (↑((kappaHat (↑p : ℂ) 0).re) : ℂ) := by
      simpa only [Complex.ofReal_zero] using hRegular.1
    have hNN : 0 ≤ (kappaHat (↑p : ℂ) 0).re := by
      simpa only [Complex.ofReal_zero] using hRegular.2.1
    have hNZ : kappaHat (↑p : ℂ) 0 ≠ 0 := by
      simpa only [add_zero,Complex.ofReal_zero] using (hRatio 0 0 (le_refl 0) (le_refl 0)).2.1
    refine lt_of_le_of_ne hNN ?_
    intro he
    exact hNZ (hR.trans (by rw [← he,Complex.ofReal_zero]))
  have hVFin : (∫⁻ z, ENNReal.ofReal (Real.exp (-p*z.1)) ∂V) < ⊤ := by
    have he := (hVL p 0 hp.le (le_refl 0)).2.2
    change (∫⁻ z, ENNReal.ofReal (Real.exp (-p*z.1-0*z.2)) ∂V) =
      (ENNReal.ofReal (kappaHat (↑p : ℂ) (↑(0:ℝ) : ℂ)).re)⁻¹ at he
    simp only [zero_mul,sub_zero,Complex.ofReal_zero] at he
    rw [he]
    exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hVpos)))
  have hUpos : 0 < (kappa (↑p : ℂ) 0).re := by
    have hRegular := hUL p 0 hp.le (le_refl 0)
    have hR : kappa (↑p : ℂ) 0 = (↑((kappa (↑p : ℂ) 0).re) : ℂ) := by
      simpa only [Complex.ofReal_zero] using hRegular.1
    have hNN : 0 ≤ (kappa (↑p : ℂ) 0).re := by
      simpa only [Complex.ofReal_zero] using hRegular.2.1
    have hNZ : kappa (↑p : ℂ) 0 ≠ 0 := by
      simpa only [add_zero,Complex.ofReal_zero] using (hRatio 0 0 (le_refl 0) (le_refl 0)).1
    refine lt_of_le_of_ne hNN ?_
    intro he
    exact hNZ (hR.trans (by rw [← he,Complex.ofReal_zero]))
  have hUFin : (∫⁻ z, ENNReal.ofReal (Real.exp (-p*z.1)) ∂U) < ⊤ := by
    have he := (hUL p 0 hp.le (le_refl 0)).2.2
    change (∫⁻ z, ENNReal.ofReal (Real.exp (-p*z.1-0*z.2)) ∂U) =
      (ENNReal.ofReal (kappa (↑p : ℂ) (↑(0:ℝ) : ℂ)).re)⁻¹ at he
    simp only [zero_mul,sub_zero,Complex.ofReal_zero] at he
    rw [he]
    exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hUpos)))
  letI : SigmaFinite V := sigmaFiniteBivariatePotentialOfFiniteExponentialTiltV1 V p hVFin
  have hUSF : SigmaFinite U := sigmaFiniteBivariatePotentialOfFiniteExponentialTiltV1 U p hUFin
  exact ⟨hA,hB,hUSF,inferInstance,normalizedDiscountedRewardFromEpochRatiosV1 P A B hA hB hApos hBpos hProd
    U V p hp kappa kappaHat
    (fun a b ha hb => ⟨⟨(hUL a b ha hb).1,(hUL a b ha hb).2.1⟩,
      ⟨(hVL a b ha hb).1,(hVL a b ha hb).2.1⟩⟩)
    (fun a b ha hb => (hUL a b ha.le hb).2.2)
    (fun a b ha hb => (hVL a b ha.le hb).2.2)
    (hNorm p hp) hRatio⟩

private theorem equalNormalisedDiscountsImplyEqualOccupationV1
    {E D : Type} [MeasurableSpace E] [MeasurableSpace D]
    (M : Measure E) (N : Measure D)
    (f : E → ENNReal) (g : D → ENNReal)
    (hf : Measurable f) (hg : Measurable g)
    (T : E → ℝ) (S : D → ℝ)
    (hT : Measurable T) (hS : Measurable S)
    (hT₀ : ∀ x, 0 ≤ T x) (hS₀ : ∀ y, 0 ≤ S y)
    (hEq : ∀ q : ℝ, 0 < q →
      ENNReal.ofReal q * (∫⁻ x, ENNReal.ofReal (Real.exp (-q * T x)) * f x ∂M) =
        ENNReal.ofReal q * (∫⁻ y, ENNReal.ofReal (Real.exp (-q * S y)) * g y ∂N)) :
    (∫⁻ x, f x ∂M) = ∫⁻ y, g y ∂N := by
  let q (n : Nat) := (1 / 2 : ℝ)^n
  have hq0 (n : Nat) : 0 < q n := by dsimp [q]; positivity
  have hqM : Antitone q := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp only [q]
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)
  have hqT : Tendsto q atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [← removePositiveExponentialDiscountByMonotoneLIntegralV1 M f hf T hT hT₀ q
    (fun n => (hq0 n).le) hqM hqT,
    ← removePositiveExponentialDiscountByMonotoneLIntegralV1 N g hg S hS hS₀ q
    (fun n => (hq0 n).le) hqM hqT]
  congr 1
  funext n
  have hne : ENNReal.ofReal (q n) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (hq0 n))
  apply (ENNReal.mul_left_inj hne ENNReal.ofReal_ne_top).mp
  simpa only [mul_comm (ENNReal.ofReal (q n))] using hEq (q n) (hq0 n)

private theorem exponentialClockFubiniForAEMeasurableRewardV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Q : Measure (Omega × NNReal)) (q : ℝ) (hq : 0 < q)
    (hFub : ∀ K : Omega × NNReal → ENNReal, Measurable K →
      (∫⁻ z, K z ∂Q) = ENNReal.ofReal q *
        (∫⁻ w : Omega, ∫⁻ t : ℝ in Ioi 0,
          ENNReal.ofReal (Real.exp (-q*t)) * K (w,t.toNNReal) ∂volume ∂P))
    (f : Omega × NNReal → ENNReal) (hf : AEMeasurable f Q) :
    (∫⁻ z, f z ∂Q) = ENNReal.ofReal q *
      (∫⁻ w : Omega, ∫⁻ t : ℝ in Ioi 0,
        ENNReal.ofReal (Real.exp (-q*t)) * f (w,t.toNNReal) ∂volume ∂P) ∧
    ∃ g : Omega × NNReal → ENNReal, Measurable g ∧
      ∀ᵐ w ∂P, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 0)),
        f (w,t.toNNReal) = g (w,t.toNNReal) := by
  classical
  obtain ⟨g,hgm,hfg⟩ := hf
  let V := (volume : Measure ℝ).restrict (Ioi 0)
  let d (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  have hd : Measurable d := by dsimp only [d]; fun_prop
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
  let K : Omega × NNReal → ENNReal := N.indicator (fun _ => 1)
  have hKm : Measurable K := measurable_const.indicator hNm
  let W (w : Omega) (t : ℝ) := d t * K (w,t.toNNReal)
  have hW : Measurable (Function.uncurry W) := by
    change Measurable (fun z : Omega × ℝ => d z.2 * K (z.1,z.2.toNNReal))
    exact (hd.comp measurable_snd).mul (hKm.comp
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
  have hWsection (w : Omega) : Measurable (W w) :=
    hW.comp (measurable_const.prodMk measurable_id)
  have hz := hFub K hKm
  change (∫⁻ z, K z ∂Q) = ENNReal.ofReal q * (∫⁻ w, ∫⁻ t, W w t ∂V ∂P) at hz
  have hNK : (∫⁻ z, K z ∂Q) = 0 :=
    (lintegral_indicator_one (μ := Q) hNm).trans hN0
  rw [hNK] at hz
  have hOuter : (∫⁻ w, ∫⁻ t, W w t ∂V ∂P) = 0 := by
    rcases mul_eq_zero.mp hz.symm with h | h
    · exact ((ne_of_gt (ENNReal.ofReal_pos.mpr hq)) h).elim
    · exact h
  have hInner : ∀ᵐ w ∂P, (∫⁻ t, W w t ∂V) = 0 :=
    (lintegral_eq_zero_iff' hW.lintegral_prod_right.aemeasurable).mp hOuter
  have hAE : ∀ᵐ w ∂P, ∀ᵐ t ∂V, f (w,t.toNNReal) = g (w,t.toNNReal) := by
    filter_upwards [hInner] with w hw
    have hZ := (lintegral_eq_zero_iff' (hWsection w).aemeasurable).mp hw
    filter_upwards [hZ] with t ht
    by_contra! hfne
    have hM : (w,t.toNNReal) ∈ N := hN hfne
    have hpos : 0 < d t := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    change d t * K (w,t.toNNReal) = 0 at ht
    rw [show K (w,t.toNNReal) = 1 from indicator_of_mem hM _,mul_one] at ht
    exact (ne_of_gt hpos) ht
  refine ⟨?_,g,hgm,hAE⟩
  rw [lintegral_congr_ae hfg,hFub g hgm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hAE] with w hw
  apply lintegral_congr_ae
  filter_upwards [hw] with t ht
  rw [ht]

private theorem actualLadderOccupationOfStrictPrefixRewardV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → ℝ)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (U₀ V₀ : Measure (NNReal × ℝ))
    (psi : ℝ → ℂ) (kappa kappaHat : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (hKappa : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b))
    (hKappaHat : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappaHat a b))
    (hHol : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappa a) {b : ℂ | 0 < b.re})
    (hHolHat : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappaHat a) {b : ℂ | 0 < b.re})
    (hCon : ContinuousOn (fun ab : ℂ × ℂ => kappa ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hConHat : ContinuousOn (fun ab : ℂ × ℂ => kappaHat ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hBoundary : ∀ theta : ℝ,
      kappa 0 (-Complex.I * (↑theta : ℂ)) * kappaHat 0 (Complex.I * (↑theta : ℂ)) = psi theta)
    (hU₀ : ∀ C : Set (NNReal × ℝ), MeasurableSet C →
      U₀ C = ∫⁻ r : ℝ in Ici 0, P {w | let t := inverseLocalTime Lup r.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ C} ∂volume)
    (hV₀ : ∀ C : Set (NNReal × ℝ), MeasurableSet C →
      V₀ C = ∫⁻ r : ℝ in Ici 0, P {w | let t := inverseLocalTime Ldown r.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum (fun s w => -X s w) (t.untopD 0) w) ∈ C} ∂volume)
    (f : (ℝ × ℝ) × (ℝ × ℝ) → ENNReal) (hf : Measurable f) :
    let cast (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),z.2)
    SigmaFinite U₀ ∧ SigmaFinite V₀ ∧
      (∫⁻ w : Omega, ∫⁻ u : ℝ in Ioi 0,
        let t := u.toNNReal
        let g := sSup {r : NNReal | r < t ∧ X r w = runningMaximum X r w}
        let high := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
        f (((g : ℝ),high),(((t-g : NNReal) : ℝ),high-Xleft t w)) ∂volume ∂P) =
      ∫⁻ z, f (Prod.map cast cast z) ∂(U₀.prod V₀) := by
  classical
  dsimp only
  let cast (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),z.2)
  let C (z : (NNReal × ℝ) × (NNReal × ℝ)) := Prod.map cast cast z
  let R (w : Omega) (t : NNReal) :=
    let g := sSup {r : NNReal | r < t ∧ X r w = runningMaximum X r w}
    let high := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
    f (((g : ℝ),high),(((t-g : NNReal) : ℝ),high-Xleft t w))
  let V := (volume : Measure ℝ).restrict (Ioi 0)
  have hc : Measurable cast :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  have hC : Measurable C := (hc.comp measurable_fst).prodMk (hc.comp measurable_snd)
  have hDiscount :
      ∀ p : ℝ, 0 < p →
        SigmaFinite U₀ ∧ SigmaFinite V₀ ∧
        (∃ g : Omega × NNReal → ENNReal, Measurable g ∧
          ∀ᵐ w ∂P, ∀ᵐ t ∂V, R w t.toNNReal = g (w,t.toNNReal)) ∧
        ENNReal.ofReal p * (∫⁻ w, ∫⁻ t, ENNReal.ofReal (Real.exp (-p*t)) *
          R w t.toNNReal ∂V ∂P) =
          ENNReal.ofReal p * (∫⁻ z, ENNReal.ofReal
            (Real.exp (-p*((z.1.1 : ℝ)+(z.2.1 : ℝ)))) * f (C z) ∂(U₀.prod V₀)) := by
    intro p hp
    obtain ⟨mu,hmu,hData⟩ := noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
      P p hp F X Lup Ldown hX hNonCompound hLup hLdown
    letI : IsProbabilityMeasure mu := hmu
    let Q := P.prod mu
    let F' (t : NNReal) := (F t).comap (Prod.fst : Omega × NNReal → Omega)
    let X' (t : NNReal) (z : Omega × NNReal) := X t z.1
    let L' (t : NNReal) (z : Omega × NNReal) := Xleft t z.1
    let LU (t : NNReal) (z : Omega × NNReal) := Lup t z.1
    let LV (t : NNReal) (z : Omega × NNReal) := Ldown t z.1
    let e (z : Omega × NNReal) := z.2
    obtain ⟨hX',hNC',hU',hV',he,hInd,hInt,hFub⟩ := hData
    have hCyl (D : Set Omega) : Q (Prod.fst ⁻¹' D) = P D := by
      have hEq : (Prod.fst : Omega × NNReal → Omega) ⁻¹' D = D ×ˢ (univ : Set NNReal) := by
        ext z
        simp
      change (P.prod mu) (Prod.fst ⁻¹' D) = P D
      rw [hEq,Measure.prod_prod,measure_univ,mul_one]
    have hPsi' : ∀ (t : NNReal) (theta : ℝ),
        (∫ z, Complex.exp (Complex.I * (↑(theta * X' t z) : ℂ)) ∂Q) =
          Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta) := by
      intro t theta
      exact (hInt (fun w => Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)))).trans (hPsi t theta)
    have hK' : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ z, let t := inverseLocalTime LU r z
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X' (t.untopD 0) z) : ℂ))) ∂Q) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b) := by
      intro a b ha hb r
      exact (hInt (fun w => let t := inverseLocalTime Lup r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))))).trans (hKappa a b ha hb r)
    have hKH' : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ z, let t := inverseLocalTime LV r z
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X' s w) (t.untopD 0) z) : ℂ))) ∂Q) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappaHat a b) := by
      intro a b ha hb r
      exact (hInt (fun w => let t := inverseLocalTime Ldown r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))))).trans (hKappaHat a b ha hb r)
    have hUP (C : Set (NNReal × ℝ)) (hC : MeasurableSet C) :
        U₀ C = ∫⁻ r : ℝ in Ici 0, Q {z | let t := inverseLocalTime LU r.toNNReal z
          t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X' (t.untopD 0) z) ∈ C} ∂volume := by
      rw [hU₀ C hC]
      apply lintegral_congr
      intro r
      exact (hCyl _).symm
    have hVP (C : Set (NNReal × ℝ)) (hC : MeasurableSet C) :
        V₀ C = ∫⁻ r : ℝ in Ici 0, Q {z | let t := inverseLocalTime LV r.toNNReal z
          t ≠ ⊤ ∧ (t.untopD 0,runningMaximum (fun s w => -X' s w) (t.untopD 0) z) ∈ C} ∂volume := by
      rw [hV₀ C hC]
      apply lintegral_congr
      intro r
      exact (hCyl _).symm
    have hLeft' : Kyprianou.Ch05.IsLeftLimitVersion Q X' L' := by
      rw [Kyprianou.Ch05.IsLeftLimitVersion,ae_iff]
      change Q (Prod.fst ⁻¹' {w | ¬ ∀ t : NNReal, 0 < t →
        Tendsto (fun s => X s w) (nhdsWithin t (Iio t)) (nhds (Xleft t w))}) = 0
      rw [hCyl]
      exact ae_iff.mp hLeft
    have hPos : ∀ᵐ z ∂Q, 0 < e z := by
      apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const measurable_snd)).2
      simpa [e] using he 0
    obtain ⟨hA,hB,hUS,hVS,hReward⟩ :=
      normalisedActualLadderRewardAtIndependentExponentialHorizonV1 Q X' F' LU LV U₀ V₀ e p psi kappa kappaHat
        hp hX' hNC' hU' hV' measurable_snd he hInd hPsi' hK' hKH' hHol hHolHat hCon hConHat hBoundary hUP hVP
    have hUS' : SigmaFinite U₀ := SigmaFinite.of_map U₀ hc.aemeasurable hUS
    have hVS' : SigmaFinite V₀ := SigmaFinite.of_map V₀ hc.aemeasurable hVS
    letI : SigmaFinite U₀ := hUS'
    letI : SigmaFinite V₀ := hVS'
    have hCoord := strictPrefixCoordinatesAtIndependentLevyHorizonV1 Q X' L' hX' hLeft' e measurable_snd hPos hInd
    have hEq : (fun z : Omega × NNReal => R z.1 z.2) =ᵐ[Q] (fun z =>
      f (((lastEpochAtRunningMaximum X' (e z) z : ℝ),runningMaximum X' (e z) z),
        (((e z-lastEpochAtRunningMaximum X' (e z) z : NNReal) : ℝ),
          runningMaximum X' (e z) z-X' (e z) z))) := by
      filter_upwards [hCoord] with z hz
      let G := sSup {r : NNReal | r < e z ∧ X' r z = runningMaximum X' r z}
      let H := sSup {h : ℝ | ∃ r : NNReal, r < e z ∧ h = X' r z}
      change f (((G : ℝ),H),(((e z - G : NNReal) : ℝ),H-L' (e z) z)) =
        f (((lastEpochAtRunningMaximum X' (e z) z : ℝ),runningMaximum X' (e z) z),
          (((e z-lastEpochAtRunningMaximum X' (e z) z : NNReal) : ℝ),
            runningMaximum X' (e z) z-X' (e z) z))
      have hH : H = runningMaximum X' (e z) z := hz.1
      have hG : G = lastEpochAtRunningMaximum X' (e z) z := hz.2.1
      rw [hH,hG,hz.2.2]
    have hPair : AEMeasurable (fun z : Omega × NNReal =>
      (((lastEpochAtRunningMaximum X' (e z) z : ℝ),runningMaximum X' (e z) z),
        (((e z-lastEpochAtRunningMaximum X' (e z) z : NNReal) : ℝ),
          runningMaximum X' (e z) z-X' (e z) z))) Q := hA.prodMk hB
    have hMeas : AEMeasurable (fun z : Omega × NNReal => R z.1 z.2) Q :=
      (hf.comp_aemeasurable hPair).congr hEq.symm
    obtain ⟨hChron,hVersion⟩ :=
      exponentialClockFubiniForAEMeasurableRewardV1 P Q p hp hFub (fun z => R z.1 z.2) hMeas
    refine ⟨hUS',hVS',hVersion,?_⟩
    rw [← hChron,lintegral_congr_ae hEq]
    have he := hReward f hf
    rw [Measure.map_prod_map U₀ V₀ hc hc] at he
    let fP (z : (ℝ × ℝ) × (ℝ × ℝ)) := ENNReal.ofReal (Real.exp (-p*(z.1.1+z.2.1))) * f z
    have hPf : Measurable fP := (by fun_prop : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (Real.exp (-p*(z.1.1+z.2.1))))).mul hf
    rw [lintegral_map hPf hC] at he
    exact he
  obtain ⟨hUS,hVS,⟨g,hgm,hEq⟩,_⟩ := hDiscount 1 zero_lt_one
  letI : SigmaFinite U₀ := hUS
  letI : SigmaFinite V₀ := hVS
  let M := P.prod V
  let W (z : Omega × ℝ) := g (z.1,z.2.toNNReal)
  let T (z : Omega × ℝ) := max z.2 0
  let S (z : (NNReal × ℝ) × (NNReal × ℝ)) := ((z.1.1 : ℝ)+(z.2.1 : ℝ))
  have hW : Measurable W := hgm.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  have hT : Measurable T := measurable_snd.max measurable_const
  have hS : Measurable S := by fun_prop
  have hE :
      (∫⁻ z, W z ∂M) = ∫⁻ z, f (C z) ∂(U₀.prod V₀) := by
    apply equalNormalisedDiscountsImplyEqualOccupationV1 M (U₀.prod V₀) W (f ∘ C)
      hW (hf.comp hC) T S hT hS (fun _ => le_max_right _ _) (fun _ => by positivity)
    intro p hp
    have hraw := (hDiscount p hp).2.2.2
    have hpW : Measurable (fun z : Omega × ℝ => ENNReal.ofReal (Real.exp (-p*T z)) * W z) :=
      (by fun_prop : Measurable (fun z : Omega × ℝ => ENNReal.ofReal (Real.exp (-p*T z)))) |>.mul hW
    rw [show M = P.prod V from rfl,lintegral_prod _ hpW.aemeasurable]
    have hCompat : (∫⁻ w, ∫⁻ t, ENNReal.ofReal (Real.exp (-p * T (w,t))) * W (w,t) ∂V ∂P) =
        ∫⁻ w, ∫⁻ t, ENNReal.ofReal (Real.exp (-p*t)) * R w t.toNNReal ∂V ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hEq] with w hw
      apply lintegral_congr_ae
      have hVpos : ∀ᵐ t ∂V, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
      filter_upwards [hw,hVpos] with t ht hpos
      change ENNReal.ofReal (Real.exp (-p * max t 0)) * g (w,t.toNNReal) =
        ENNReal.ofReal (Real.exp (-p*t)) * R w t.toNNReal
      rw [max_eq_left (mem_Ioi.mp hpos).le,ht]
    rw [hCompat]
    exact hraw
  refine ⟨hUS,hVS,?_⟩
  rw [← hE,show M = P.prod V from rfl,lintegral_prod _ hW.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hEq] with w hw
  exact lintegral_congr_ae hw

private theorem finiteQuadraticLevyWeightGivesSigmaFiniteV1
    (Pi : Measure ℝ) (h0 : Pi {0} = 0)
    (hFin : (∫⁻ x : ℝ, ENNReal.ofReal (min 1 (x^2)) ∂Pi) < ⊤) :
    SigmaFinite Pi := by
  let f (z : ℝ) := if z = 0 then (1 : ENNReal) else ENNReal.ofReal (min 1 (z^2))
  have hm : Measurable f := by
    apply Measurable.ite (measurableSet_singleton 0) measurable_const
    fun_prop
  have hn (z : ℝ) : f z ≠ 0 := by
    by_cases hz : z = 0
    · simp [f,hz]
    · change (if z = 0 then (1 : ENNReal) else ENNReal.ofReal (min 1 (z^2))) ≠ 0
      rw [if_neg hz]
      exact ENNReal.ofReal_ne_zero_iff.mpr (lt_min (by norm_num) (sq_pos_of_ne_zero hz))
  have ht (z : ℝ) : f z ≠ ⊤ := by
    by_cases hz : z = 0 <;> simp [f,hz,ENNReal.ofReal_ne_top]
  have hEq : f =ᵐ[Pi] fun z => ENNReal.ofReal (min 1 (z^2)) := by
    have h : ∀ᵐ z ∂Pi, z ≠ 0 := by
      rw [ae_iff]
      simpa using h0
    filter_upwards [h] with z hz
    exact if_neg hz
  letI : IsFiniteMeasure (Pi.withDensity f) := ⟨by
    rw [withDensity_apply f MeasurableSet.univ,Measure.restrict_univ,lintegral_congr_ae hEq]
    exact hFin⟩
  rw [← withDensity_inv_same (μ := Pi) hm (Filter.Eventually.of_forall hn)
    (Filter.Eventually.of_forall ht)]
  exact SigmaFinite.withDensity_of_ne_top' (fun z => ENNReal.inv_ne_top.mpr (hn z))

private theorem quintupleRectangleLadderPayoffMeasurableV1
    (Pi : Measure ℝ) [SFinite Pi] (x : ℝ)
    (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (ht : MeasurableSet At) (hs : MeasurableSet As) (hu : MeasurableSet Au)
    (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      let g := z.1.1.toNNReal
      let t := z.2.1.toNNReal
      let high := z.1.2
      let d := z.2.2
      let v := x-high+d
      if t ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
        (x-high) ∈ Ay ∧ v ∈ Av
      then Pi {y : ℝ | 0 < y-v ∧ y-v ∈ Au} else 0) := by
  let E := (ℝ × ℝ) × (ℝ × ℝ)
  let g (z : E) := z.1.1.toNNReal
  let t (z : E) := z.2.1.toNNReal
  let high (z : E) := z.1.2
  let d (z : E) := z.2.2
  let v (z : E) := x-high z+d z
  have hmG : Measurable g := measurable_real_toNNReal.comp measurable_fst.fst
  have hmT : Measurable t := measurable_real_toNNReal.comp measurable_snd.fst
  have hmH : Measurable high := measurable_fst.snd
  have hmD : Measurable d := measurable_snd.snd
  have hmV : Measurable v := (hmH.const_sub x).add hmD
  have hmU : Measurable (fun z : E × ℝ => z.2 - v z.1) :=
    measurable_snd.sub (hmV.comp measurable_fst)
  let A : Set (E × ℝ) := {z | 0 < z.2-v z.1 ∧ z.2-v z.1 ∈ Au}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hmU).inter (hu.preimage hmU)
  let J (z : E) := Pi {y : ℝ | 0 < y-v z ∧ y-v z ∈ Au}
  have hJ : Measurable J := by
    let W (z : E) (y : ℝ) : ENNReal := A.indicator (fun _ => 1) (z,y)
    have hw : Measurable (Function.uncurry W) := measurable_const.indicator hA
    have hm := hw.lintegral_prod_right (ν := Pi)
    have he : J = fun z => ∫⁻ y, W z y ∂Pi := by
      funext z
      have hp : Measurable (fun y : ℝ => (z,y)) := measurable_const.prodMk measurable_id
      have hEr : MeasurableSet {y : ℝ | 0 < y-v z ∧ y-v z ∈ Au} := hp hA
      exact (lintegral_indicator_one (μ := Pi) hEr).symm
    rw [he]
    exact hm
  change Measurable (fun z : E =>
    if t z ∈ At ∧ g z ∈ As ∧ 0 ≤ high z ∧ high z ≤ x ∧ 0 ≤ d z ∧
      (x-high z) ∈ Ay ∧ v z ∈ Av
    then J z else 0)
  apply Measurable.ite _ hJ measurable_const
  exact (ht.preimage hmT).inter ((hs.preimage hmG).inter
    ((measurableSet_le measurable_const hmH).inter ((measurableSet_le hmH measurable_const).inter
      ((measurableSet_le measurable_const hmD).inter
        ((hy.preimage (hmH.const_sub x)).inter (hv.preimage hmV))))))

private theorem actualLadderExponentMatchesSpecifiedSpatialFactorV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (kappa : ℂ → ℂ → ℂ) (k : ℂ → ℂ)
    (hKappa : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b))
    (b : ℂ) (hb : 0 ≤ b.re)
    (hBoundary : ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-b * (↑(runningMaximum X (t.untopD 0) w) : ℂ)) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*k b)) :
    kappa 0 b = k b := by
  apply complexExponentialSemigroupParameterUniqueV1
  intro r hr
  have h1 := hKappa 0 b (by simp) hb r.toNNReal
  have h2 := hBoundary r.toNNReal
  simp only [zero_mul,zero_add,neg_mul,Real.coe_toNNReal r hr] at h1 h2
  simpa only [neg_mul] using h1.symm.trans h2

private theorem realLevyProcessPullsBackAlongMeasurePreservingV1
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (Q : Measure E)
    (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess Q (fun t z => X t (pi z)) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  have hae (p : Omega → Prop) (hh : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂Q, p (pi z) := by
    rw [ae_iff] at hh ⊢
    obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hh
    apply measure_mono_null (preimage_mono hN)
    rw [← Measure.map_apply hpi.measurable hmN,hpi.map_eq,hz]
  have hme (B : Set Omega) (hB : MeasurableSet B) : Q (pi ⁻¹' B) = P B := by
    rw [← Measure.map_apply hpi.measurable hB,hpi.map_eq]
  refine ⟨fun t => (hm t).comp hpi.measurable,hae _ h0,?_,?_,hae _ hPath⟩
  · intro s t
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ pi) Q =
      Measure.map (X t ∘ pi) Q
    rw [← Measure.map_map hDelta hpi.measurable,← Measure.map_map (hm t) hpi.measurable,hpi.map_eq]
    exact hS s t
  · intro n times htimes A hA
    let D (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
    have hD (i : Fin n) : Measurable (D i) := (hm _).sub (hm _)
    have hAll : MeasurableSet {w | ∀ i : Fin n, D i w ∈ A i} := by
      rw [show {w | ∀ i : Fin n, D i w ∈ A i} = ⋂ i : Fin n, (D i) ⁻¹' A i from by ext w; simp]
      exact MeasurableSet.iInter fun i => hD i (hA i)
    change Q (pi ⁻¹' {w | ∀ i : Fin n, D i w ∈ A i}) =
      ∏ i : Fin n, Q (pi ⁻¹' (D i ⁻¹' A i))
    rw [hme _ hAll]
    simp_rw [hme _ (hD _ (hA _))]
    exact hI n times htimes A hA
private theorem actualRegularInverseLadderBivariateExponentOnAnySpaceFromClockComparisonV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hRegular : IsRegularFor P X 0 (Ici 0))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComparison : ∀
      (G : NNReal → MeasurableSpace (NullMeasurableSpace Omega P))
      (L₀ : NNReal → NullMeasurableSpace Omega P → NNReal),
      IsAdmissibleLocalTimeAtMaximum P.completion G
        (fun t (w : NullMeasurableSpace Omega P) => X t w) L₀ →
      (∀ᵐ w ∂P.completion, Continuous (fun t => L₀ t w) ∧ L₀ 0 w = 0) →
      ∃ c : NNReal, 0 < c ∧ ∀ᵐ w ∂P.completion, ∀ t, L t w = c * L₀ t w) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by
  classical
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Omega P → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
  have hX' : IsRealLevyProcess P.completion X' :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hRegular' : IsRegularFor P.completion X' 0 (Ici 0) := hRegular
  obtain ⟨G,L₀,k,hG,hL₀,hCont₀,hExp,hCont,hDiff⟩ :=
    canonicalRegularInverseLadderBivariateExponentV1 P.completion X' hX' hRegular'
  obtain ⟨c,hc,hScale⟩ := hComparison (fun t => G t) L₀ hL₀ hCont₀
  have hex (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ w, let τ := inverseLocalTime L₀ r w
        if τ = ⊤ then (0 : ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal):ℝ):ℂ) -
          b * (↑(runningMaximum X' (τ.untopD 0) w):ℂ)) ∂P.completion) =
      Complex.exp (-(↑(r:ℝ):ℂ) * k a b) := by
    simpa only [neg_add_rev,neg_mul,sub_eq_add_neg,add_comm] using hExp a b ha hb r
  obtain ⟨hScaled,hCT,_⟩ := actualLadderExponentTransportUnderClockScaleV1
    P.completion X' L₀ L' c hc hScale k hex hCont (fun a ha => hDiff a ha.le)
  let j (a b : ℂ) := k a b / (↑(c:ℝ):ℂ)
  obtain ⟨hF,_,hLmLocal,hShape,_,_,_,_⟩ := hL
  have hLm' (t : NNReal) : Measurable (L' t) := ((hLmLocal t).mono (hF.2 t) le_rfl).comp hpi
  have hMono' : ∀ᵐ w ∂P.completion, Monotone (fun r => L' r w) := by
    have h : ∀ᵐ w ∂P, Monotone (fun r => L r w) := hShape.mono (fun w hw => hw.2.1)
    exact h
  obtain ⟨I,H,K,hI,hH,hK,hAE,_,_⟩ :=
    actualBivariateLadderKernelMeasurableV1 P.completion X' L' hX' hLm' hMono'
  refine ⟨j,?_,hCT,fun a ha => (hDiff a ha).div_const _⟩
  intro a b ha hb r
  let f (w : Omega) : ℂ := let t := inverseLocalTime L r w
      if t = ⊤ then 0 else Complex.exp
        (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ)))
  let g (w : NullMeasurableSpace Omega P) : ℂ :=
    if I ((r : ℝ),w) = ⊤ then 0 else Complex.exp
      (-(a * (↑(H ((r : ℝ),w)).1 : ℂ) + b * (↑(H ((r : ℝ),w)).2 : ℂ)))
  have hg : Measurable g := by
    have hp : Measurable (fun w : NullMeasurableSpace Omega P => ((r : ℝ),w)) :=
      measurable_const.prodMk measurable_id
    have hH' := hH.comp hp
    refine Measurable.ite ((hI.comp hp) (measurableSet_singleton ⊤)) measurable_const (Measurable.cexp ?_)
    exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hH'.fst)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hH'.snd))).neg
  have hfg : f =ᵐ[P] fun w => g w := by
    have hAE' : ∀ᵐ w ∂P, ∀ s : ℝ,
        I (s,w) = inverseLocalTime L s.toNNReal w ∧
        H (s,w) = ((((inverseLocalTime L s.toNNReal w).untopD 0 : NNReal) : ℝ),
          runningMaximum X ((inverseLocalTime L s.toNNReal w).untopD 0) w) := hAE
    filter_upwards [hAE'] with w hw
    obtain ⟨hi,hh⟩ := hw (r : ℝ)
    have he : (r : ℝ).toNNReal = r := by simp
    rw [he] at hi hh
    simp only [f,g,hi,hh]
  have hf : AEStronglyMeasurable f P :=
    ((show NullMeasurable (fun w : Omega => g w) P from fun _ hs => hg hs).aemeasurable.aestronglyMeasurable).congr hfg.symm
  have htrans : (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
    let hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
      fun _ hs => hs.nullMeasurableSet
    have htrim : P.completion.trim hle = P := by
      apply @Measure.ext Omega m
      intro B hB
      exact (trim_measurableSet_eq (μ := P.completion) hle hB).trans rfl
    have hf' : AEStronglyMeasurable f (P.completion.trim hle) :=
      (congrArg (fun Q : @Measure Omega m => AEStronglyMeasurable f Q) htrim).mpr hf
    exact (integral_trim_ae hle hf').trans (congrArg (fun Q : Measure Omega => ∫ w, f w ∂Q) htrim)
  change (∫ w, f w ∂P) = _
  rw [← htrans]
  change (∫ w : NullMeasurableSpace Omega P, let t := inverseLocalTime L' r w
    if t = ⊤ then 0 else Complex.exp
      (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
        b * (↑(runningMaximum X' (t.untopD 0) w) : ℂ))) ∂P.completion) = _
  simpa only [j,neg_add_rev,neg_mul,sub_eq_add_neg,add_comm] using hScaled a b ha hb r


private theorem actualRegularInverseLadderBivariateExponentOnAnySpaceV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hRegular : IsRegularFor P X 0 (Ici 0))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by
  apply actualRegularInverseLadderBivariateExponentOnAnySpaceFromClockComparisonV1 P F X L hX hRegular hL
  intro G L₀ hL₀ hCont₀
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Omega P → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
  let F' (t : NNReal) : MeasurableSpace (NullMeasurableSpace Omega P) := F t
  have hX' : IsRealLevyProcess P.completion X' :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hL' : IsAdmissibleLocalTimeAtMaximum P.completion F' X' L' :=
    admissibleLocalTimePreservedByMeasureCompletionV1 P F X L hL
  have hRegular' : IsRegularFor P.completion X' 0 (Ici 0) := hRegular
  exact continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
    P.completion G F' X' L₀ L' hX' hL₀ hL' hCont₀ (hL'.2.2.2.2.2.2.1 hRegular')

private theorem actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by
  rcases Kyprianou.Ch06.closedEntranceZeroOneWithoutCompleteness P X hX with hRegular | hIrregular
  · exact actualRegularInverseLadderBivariateExponentOnAnySpaceV1 P F X L hX hRegular hL
  · exact actualMarkedInverseLadderBivariateExponentOnAnySpaceV1 P X L hX hIrregular
      (hL.2.2.2.2.2.2.2 hIrregular)

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (U Uhat : Measure (NNReal × Real))
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
       P F (fun t omega => -X t omega) Ldown)
    (hUPotential : ∀ C : Set (NNReal × Real), MeasurableSet C →
       U C = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           ((tau.untopD 0),
            Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∈ C}
          ∂volume)
    (hUhatPotential : ∀ C : Set (NNReal × Real), MeasurableSet C →
       Uhat C = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           ((tau.untopD 0),
            Kyprianou.Ch06.runningMaximum
              (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ C}
          ∂volume)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
       Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalisation : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta) :
    ∀ x : Real, 0 < x →
      ∀ (At As : Set NNReal) (Au Av Ay : Set Real),
      MeasurableSet At → MeasurableSet As →
      MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay →
      (∀ u : Real, u ∈ Au → 0 < u) →
      (∀ v : Real, v ∈ Av → 0 ≤ v) →
      (∀ y : Real, y ∈ Ay → 0 ≤ y ∧ y ≤ x) →
      ∫⁻ omega, ∫⁻ u : Real in Set.Ioi 0,
        let t := Real.toNNReal u
        let g := sSup {r : NNReal | r < t ∧ X r omega = Kyprianou.Ch06.runningMaximum X r omega}
        let high := sSup {h : Real | ∃ r : NNReal, r < t ∧ h = X r omega}
        let drawdown := high - Xleft t omega
        if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ drawdown ∧
           (x - high) ∈ Ay ∧ (x - high + drawdown) ∈ Av
        then Pi {z : Real |
           0 < z - (x - high + drawdown) ∧ z - (x - high + drawdown) ∈ Au}
        else 0 ∂volume ∂P =
      ∫⁻ sh : NNReal × Real in
        {sh | sh.1 ∈ As ∧ 0 ≤ sh.2 ∧ sh.2 ≤ x},
        (∫⁻ tz : NNReal × Real in
          {tz | tz.1 ∈ At ∧ 0 ≤ tz.2},
          (if (x - sh.2) ∈ Ay ∧
              (x - sh.2 + tz.2) ∈ Av
           then Pi {z : Real |
             0 < z - (x - sh.2 + tz.2) ∧
             z - (x - sh.2 + tz.2) ∈ Au}
           else 0) ∂Uhat) ∂U := by
  classical
  obtain ⟨ku,hku,hkuc,hkuh⟩ :=
    actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F X Lup hX hUp
  have hXneg := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨kd,hkd,hkdc,hkdh⟩ :=
    actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F (fun t w => -X t w) Ldown hXneg hDown
  have hUpB (theta : ℝ) : ku 0 (-Complex.I * (↑theta : ℂ)) = kappaUp (-(Complex.I * (↑theta : ℂ))) := by
    have harg : -(Complex.I * (↑theta : ℂ)) = -Complex.I * (↑theta : ℂ) := (neg_mul _ _).symm
    rw [harg]
    refine actualLadderExponentMatchesSpecifiedSpatialFactorV1 P X Lup ku kappaUp hku
      (-Complex.I * (↑theta : ℂ)) (by simp [Complex.mul_re]) ?_
    intro r
    have hchar := hUpCharacteristic r theta
    rw [harg] at hchar
    rw [← hchar]
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ring
  have hDownB (theta : ℝ) : kd 0 (Complex.I * (↑theta : ℂ)) = kappaDown (Complex.I * (↑theta : ℂ)) := by
    exact actualLadderExponentMatchesSpecifiedSpatialFactorV1 P
      (fun s w => -X s w) Ldown kd kappaDown hkd
      (Complex.I * (↑theta : ℂ)) (by simp [Complex.mul_re]) (fun r => hDownCharacteristic r theta)
  have hBoundary (theta : ℝ) : ku 0 (-Complex.I * (↑theta : ℂ)) *
      kd 0 (Complex.I * (↑theta : ℂ)) = Psi theta := by
    rw [hUpB theta,hDownB theta]
    simpa only [neg_mul] using hWienerHopfNormalisation theta
  letI : SigmaFinite Pi := finiteQuadraticLevyWeightGivesSigmaFiniteV1 Pi hTriplet.1 hTriplet.2.1
  intro x hx At As Au Av Ay hAt hAs hAu hAv hAy hu hv hy
  let f (z : (ℝ × ℝ) × (ℝ × ℝ)) :=
    let g := z.1.1.toNNReal
    let t := z.2.1.toNNReal
    let high := z.1.2
    let d := z.2.2
    let v := x-high+d
    if t ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
      (x-high) ∈ Ay ∧ v ∈ Av
    then Pi {y : ℝ | 0 < y-v ∧ y-v ∈ Au} else 0
  have hf : Measurable f :=
    quintupleRectangleLadderPayoffMeasurableV1 Pi x At As Au Av Ay hAt hAs hAu hAv hAy
  let c (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),z.2)
  let C (z : (NNReal × ℝ) × (NNReal × ℝ)) := Prod.map c c z
  have hc : Measurable c :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  have hC : Measurable C := (hc.comp measurable_fst).prodMk (hc.comp measurable_snd)
  obtain ⟨hUS,hVS,hOcc⟩ := actualLadderOccupationOfStrictPrefixRewardV1
    P X Xleft F Lup Ldown U Uhat Psi ku kd hX hLeft hNonCompound hUp hDown hPsi
      hku hkd (fun a ha => hkuh a ha.le) (fun a ha => hkdh a ha.le)
      hkuc hkdc hBoundary hUPotential hUhatPotential f hf
  letI : SigmaFinite U := hUS
  letI : SigmaFinite Uhat := hVS
  have hLeftEq : (∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
        let t := Real.toNNReal u
        let g := sSup {r : NNReal | r < t ∧ X r w = runningMaximum X r w}
        let high := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
        let drawdown := high-Xleft t w
        if (t-g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ drawdown ∧
           (x-high) ∈ Ay ∧ (x-high+drawdown) ∈ Av
        then Pi {z : ℝ | 0 < z-(x-high+drawdown) ∧ z-(x-high+drawdown) ∈ Au}
        else 0 ∂volume ∂P) =
      ∫⁻ z, f (C z) ∂(U.prod Uhat) := by
    rw [← hOcc]
    apply lintegral_congr
    intro w
    apply lintegral_congr
    intro u
    simp [f]
  have hFc : Measurable (fun z => f (C z)) := hf.comp hC
  rw [hLeftEq,lintegral_prod _ hFc.aemeasurable]
  let E : Set (NNReal × ℝ) := {sh | sh.1 ∈ As ∧ 0 ≤ sh.2 ∧ sh.2 ≤ x}
  let D : Set (NNReal × ℝ) := {tz | tz.1 ∈ At ∧ 0 ≤ tz.2}
  let j (sh tz : NNReal × ℝ) :=
    if (x-sh.2) ∈ Ay ∧ (x-sh.2+tz.2) ∈ Av
    then Pi {z : ℝ | 0 < z-(x-sh.2+tz.2) ∧ z-(x-sh.2+tz.2) ∈ Au}
    else 0
  have hE : MeasurableSet E := (hAs.preimage measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
  have hD : MeasurableSet D :=
    (hAt.preimage measurable_fst).inter (measurableSet_le measurable_const measurable_snd)
  change (∫⁻ sh, ∫⁻ tz, f (C (sh,tz)) ∂Uhat ∂U) =
    ∫⁻ sh in E, ∫⁻ tz in D, j sh tz ∂Uhat ∂U
  rw [← lintegral_indicator hE]
  apply lintegral_congr
  intro sh
  by_cases hsh : sh ∈ E
  · rw [indicator_of_mem hsh,← lintegral_indicator hD]
    apply lintegral_congr
    intro tz
    have hh : sh.1 ∈ As ∧ 0 ≤ sh.2 ∧ sh.2 ≤ x := hsh
    by_cases htz : tz ∈ D
    · have ht : tz.1 ∈ At ∧ 0 ≤ tz.2 := htz
      simp [C,c,f,j,indicator_of_mem htz,hh.1,hh.2.1,hh.2.2,ht.1,ht.2]
    · have ht : ¬ (tz.1 ∈ At ∧ 0 ≤ tz.2) := htz
      rw [indicator_of_notMem htz]
      by_cases htt : tz.1 ∈ At
      · have hd : ¬ 0 ≤ tz.2 := fun hw => ht ⟨htt,hw⟩
        simp [C,c,f,hd]
      · simp [C,c,f,htt]
  · rw [indicator_of_notMem hsh]
    have hh : ¬ (sh.1 ∈ As ∧ 0 ≤ sh.2 ∧ sh.2 ≤ x) := hsh
    have he : (fun tz : NNReal × ℝ => f (C (sh,tz))) = fun _ => 0 := by
      funext tz
      by_cases h₁ : sh.1 ∈ As
      · by_cases h₂ : 0 ≤ sh.2
        · have h₃ : ¬ sh.2 ≤ x := fun h => hh ⟨h₁,h₂,h⟩
          simp [C,c,f,h₃]
        · simp [C,c,f,h₂]
      · simp [C,c,f,h₁]
    rw [he,lintegral_zero]
