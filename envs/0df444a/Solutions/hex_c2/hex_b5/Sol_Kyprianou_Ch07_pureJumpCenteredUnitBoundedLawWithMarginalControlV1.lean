-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpCenteredUnitBoundedLawWithMarginalControlV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T15:55:04.041529+00:00
-- url     : https://prove2.me/submissions/dccae6f8-9a51-4956-a9ca-9ed8a4f6ad7c

import Theorems.hex_52.hex_47.Thm_Kyprianou_Ch06_compoundPoissonOpenUpperEntranceIsIrregularV1
import Theorems.hex_4d.hex_66.Thm_Kyprianou_Ch07_unitBandCentringMeasurePropertiesV1
import Theorems.hex_8f.hex_c8.Thm_Kyprianou_Ch07_pureJumpModelWithIntegrableLargeJumpMeanV1
import Theorems.hex_68.hex_d1.Thm_Kyprianou_Ch07_finitePoissonMarginalPerturbationBoundV1
import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_5d.hex_5e.Def_KSATSingleFlip_Connect_SoftField
import Theorems.hex_1e.hex_db.Thm_KSATSingleFlip_Connect_compound_poisson_probability
import Theorems.hex_4e.hex_65.Thm_Kyprianou_Ch03_momentCompoundPoissonCharFunV1
import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Theorems.hex_46.hex_db.Thm_Kyprianou_Ch02_prmFiniteCompensatedStronglyAdaptedIntegrableV1
import Theorems.hex_e5.hex_40.Thm_Kyprianou_Ch02_prmFiniteCompensatedConditionalExpectationV1
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Theorems.hex_57.hex_9b.Thm_Kyprianou_Ch01_levyTripletExponentSignBridge
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
                     
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_4b.hex_3d.Thm_gaussianTwoSidedCreepingForBothRegularLaddersV1
import Theorems.hex_d2.hex_fa.Thm_gaussianHighFrequencyCoefficientOfRealTripletV1
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Theorems.hex_20.hex_a9.Thm_ProbabilityTheory_poissonExpectation_hasSum
import Theorems.hex_b2.hex_d3.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_6a.hex_cf.Thm_Kyprianou_Ch06_Bridges_closedPositiveEntranceRegularOrIrregularV2
import Theorems.hex_4e.hex_cd.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityUBV
                                                    
                                                 
                                          
open MeasureTheory ProbabilityTheory Set Filter Kyprianou Kyprianou.Ch06 Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

/-- Restrict a Lévy measure to the closed unit band and add finite endpoint
masses so that its uncompensated large-jump mean cancels the given drift. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤)) :
    ∃ (Omega' : Type) (m' : MeasurableSpace Omega'),
      letI : MeasurableSpace Omega' := m'
      ∃ (Q : Measure Omega') (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        ∃ (Y : NNReal → Omega' → ℝ) (b' : ℝ) (Kp Kn R : NNReal),
        let Pi' := Pi.restrict (Icc (-1) 1) + (Kp : ENNReal) • Measure.dirac 1 + (Kn : ENNReal) • Measure.dirac (-1)
        Kyprianou.Ch06.IsRealLevyProcess Q Y ∧
        ¬ Kyprianou.Ch06.IsCompoundPoissonProcess Q Y ∧
        Kyprianou.Ch06.IsLevyKhintchineTriplet Q Y b' 0 Pi' ∧
        ¬ ((∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi') < ⊤) ∧
        Integrable (Y 1) Q ∧ (∫ w, Y 1 w ∂Q) = 0 ∧
        (∀ (q t : ℝ), 0 ≤ q → 0 < t →
        |(∫ w, (if 0 < X t.toNNReal w then 1 - Real.exp (-q * X t.toNNReal w) else 0) ∂P) -
         (∫ w, (if 0 < Y t.toNNReal w then 1 - Real.exp (-q * Y t.toNNReal w) else 0) ∂Q)| ≤ (R : ℝ) * t) := by
  classical
  subst sigma2
  let B : Set ℝ := Icc (-1) 1
  let S : Set ℝ := {x | |x| < 1}
  let A : Set ℝ := {x | 1 ≤ |x|}
  have hS : MeasurableSet S := measurableSet_lt continuous_abs.measurable measurable_const
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  have hAS : A = Sᶜ := by
    ext x
    simp [A,S,not_lt]
  have hPi : ProbabilityTheory.IsLevyMeasure Pi := ⟨hTriplet.1,hTriplet.2.1⟩
  obtain ⟨Kp,Kn,hNu,hSmall,hSupp,hFirst,hCenter⟩ := Kyprianou.Ch07.unitBandCentringMeasurePropertiesV1 Pi b hPi
  let nu := Pi.restrict B + (Kp:ENNReal) • Measure.dirac 1 + (Kn:ENNReal) • Measure.dirac (-1)
  change ProbabilityTheory.IsLevyMeasure nu at hNu
  change nu.restrict S = Pi.restrict S at hSmall
  change IntegrableOn (fun x : ℝ => x) A nu at hFirst
  change b + (∫ x in A,x ∂nu) = 0 at hCenter
  obtain ⟨Omega',m',Q,hQ,Y,hY,hTy,hYi,hYmean⟩ := Kyprianou.Ch07.pureJumpModelWithIntegrableLargeJumpMeanV1 b nu hNu hFirst
  letI : MeasurableSpace Omega' := m'
  letI : IsProbabilityMeasure Q := hQ
  have hVar : ¬ ((∫⁻ x : ℝ in S, ENNReal.ofReal |x| ∂nu) < ⊤) := by
    rw [hSmall]
    exact hUnboundedVariation
  have hNC : ¬ IsCompoundPoissonProcess Q Y := by
    intro hc
    have hR := Kyprianou.Ch06.WorkerA.positiveRegularityUBV Q Y hY b 0 nu hTy (by
      rintro ⟨_,hf⟩
      apply hVar
      have he : S = Ioo (-1:ℝ) 1 := by
        ext x
        change |x| < (1:ℝ) ↔ -1 < x ∧ x < 1
        exact abs_lt
      rwa [he])
    have hi := Kyprianou.Ch06.compoundPoissonOpenUpperEntranceIsIrregularV1 Q Y hY hc
    unfold IsRegularFor at hR
    unfold IsIrregularFor at hi
    rw [hR] at hi
    exact one_ne_zero hi
  let core := Pi.restrict S
  have hCore : ProbabilityTheory.IsLevyMeasure core := by
    refine ⟨?_,?_⟩
    · exact le_antisymm ((Measure.restrict_le_self (μ:=Pi) (s:=S) {0}).trans_eq hPi.1) bot_le
    · exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hPi.2
  have hZero : core.restrict A = 0 := by
    rw [show core = Pi.restrict S by rfl,Measure.restrict_restrict hA,hAS,compl_inter_self,Measure.restrict_empty]
  have hCoreFirst : IntegrableOn (fun x : ℝ => x) A core := by
    change Integrable _ (core.restrict A)
    rw [hZero]
    simp
  obtain ⟨Omega0,m0,Q0,hQ0,Z,hZ,hTz,_,_⟩ := Kyprianou.Ch07.pureJumpModelWithIntegrableLargeJumpMeanV1 b core hCore hCoreFirst
  letI : MeasurableSpace Omega0 := m0
  letI : IsProbabilityMeasure Q0 := hQ0
  have hLargeFin (M : Measure ℝ) (hM : ProbabilityTheory.IsLevyMeasure M) : M A < ⊤ := by
    have hle : M A ≤ ∫⁻ x, ENNReal.ofReal (min 1 (x^2)) ∂M := by
      calc
        M A = ∫⁻ x in A, (1:ENNReal) ∂M := by simp
        _ = ∫⁻ x in A, ENNReal.ofReal (min 1 (x^2)) ∂M := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem hA] with x hx
          have hx' : 1 ≤ |x| := hx
          have hs : 1 ≤ x^2 := by nlinarith [sq_abs x]
          simp [min_eq_left hs]
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    exact hle.trans_lt hM.2
  let R : NNReal := (Pi A).toNNReal + (nu A).toNNReal
  have hR : (R:ℝ) = (Pi A).toReal + (nu A).toReal := by
    rw [show R = (Pi A).toNNReal + (nu A).toNNReal by rfl,NNReal.coe_add]
    rfl
  have hZchar (t : NNReal) (θ : ℝ) :
      charFun (Q0.map (Z t)) θ = Complex.exp ((t:ℝ) *
        (Complex.I * (↑(b*θ):ℂ) +
        ∫ x, (Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
          (if |x| < 1 then Complex.I * (↑(θ*x):ℂ) else 0)) ∂core)) := by
    rw [charFun_apply_real,integral_map (hZ.1 t).aemeasurable (by fun_prop)]
    have he : (fun w => Complex.exp ((θ:ℂ)*(Z t w:ℂ)*Complex.I)) =
        fun w => Complex.exp (Complex.I * (↑(θ*Z t w):ℂ)) := by
      funext w
      congr 1
      push_cast
      ring
    rw [he]
    simpa using hTz.2.2.2 t θ
  have hCompare {W : Type} [MeasurableSpace W] (PW : Measure W) [IsProbabilityMeasure PW]
      (V : NNReal → W → ℝ) (M : Measure ℝ)
      (hV : IsRealLevyProcess PW V) (hT : IsLevyKhintchineTriplet PW V b 0 M)
      (hLM : ProbabilityTheory.IsLevyMeasure M)
      (hSame : M.restrict S = core)
      (t : NNReal) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
      |(∫ w, f (V t w) ∂PW) - ∫ w, f (Z t w) ∂Q0| ≤ (t:ℝ)*(M A).toReal := by
    let mu := Q0.map (Z t)
    let L := M.restrict A
    letI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hZ.1 t).aemeasurable
    letI : IsProbabilityMeasure (PW.map (V t)) := Measure.isProbabilityMeasure_map (hV.1 t).aemeasurable
    letI : IsFiniteMeasure L := ⟨by rw [show L = M.restrict A by rfl,Measure.restrict_apply_univ]; exact hLargeFin M hLM⟩
    let C := KSATSingleFlip.Connect.compoundPoisson ((t:ENNReal) • L)
    obtain ⟨hProb,hCF,hBound⟩ := Kyprianou.Ch07.finitePoissonMarginalPerturbationBoundV1 mu L t f hf hf0 hf1
    change IsProbabilityMeasure (mu ∗ C) at hProb
    letI := hProb
    have hLaw : PW.map (V t) = mu ∗ C := by
      apply Measure.ext_of_charFun
      funext θ
      rw [hCF θ,hZchar]
      rw [charFun_apply_real,integral_map (hV.1 t).aemeasurable (by fun_prop)]
      have he : (fun w => Complex.exp ((θ:ℂ)*(V t w:ℂ)*Complex.I)) =
          fun w => Complex.exp (Complex.I * (↑(θ*V t w):ℂ)) := by
        funext w
        congr 1
        push_cast
        ring
      rw [he,hT.2.2.2 t θ]
      let g (x : ℝ) := Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
          (if |x| < 1 then Complex.I * (↑(θ*x):ℂ) else 0)
      have hi : Integrable g M := hT.2.2.1 θ
      have hSplit : (∫ x,g x ∂M) = (∫ x,g x ∂core) +
          (∫ x, (Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1) ∂L) := by
        have hMsplit : M.restrict S + L = M := by
          rw [show L = M.restrict A by rfl,hAS]
          exact Measure.restrict_add_restrict_compl hS
        have hI : (∫ x,g x ∂M) = (∫ x,g x ∂(M.restrict S)) + (∫ x,g x ∂L) := by
          calc
            _ = ∫ x,g x ∂(M.restrict S + L) := congrArg (fun N : Measure ℝ => ∫ x,g x ∂N) hMsplit.symm
            _ = _ := integral_add_measure hi.integrableOn hi.integrableOn
        rw [hI,hSame]
        congr 1
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hA (μ:=M)] with x hx
        have hx' : 1 ≤ |x| := hx
        simp [g,not_lt.mpr hx']
      change Complex.exp (((t:ℝ):ℂ) * (Complex.I * (↑(b*θ):ℂ) -
        ((((0:NNReal):ℝ)*θ^2/2:ℝ):ℂ) + ∫ x,g x ∂M)) = _
      rw [hSplit,← Complex.exp_add]
      congr 1
      push_cast
      simp [g]
      ring
    have hfV : (∫ w,f (V t w) ∂PW) = ∫ x,f x ∂(PW.map (V t)) :=
      (integral_map (hV.1 t).aemeasurable hf.aestronglyMeasurable).symm
    have hfZ : (∫ w,f (Z t w) ∂Q0) = ∫ x,f x ∂mu :=
      (integral_map (hZ.1 t).aemeasurable hf.aestronglyMeasurable).symm
    rw [hfV,hfZ,hLaw]
    simpa [C,L,Measure.restrict_apply_univ] using hBound
  refine ⟨Omega',m',Q,hQ,Y,b,Kp,Kn,R,hY,hNC,hTy,hVar,hYi,hYmean.trans hCenter,?_⟩
  intro q t hq ht
  let f (x : ℝ) := if 0 < x then 1-Real.exp (-q*x) else 0
  have hf : Measurable f := by
    apply Measurable.ite measurableSet_Ioi
    · fun_prop
    · exact measurable_const
  have hf0 (x : ℝ) : 0 ≤ f x := by
    dsimp [f]
    split
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    · exact le_rfl
  have hf1 (x : ℝ) : f x ≤ 1 := by
    dsimp [f]
    split
    · linarith [Real.exp_pos (-q*x)]
    · exact zero_le_one
  have h1 := hCompare P X Pi hX hTriplet hPi rfl t.toNNReal f hf hf0 hf1
  have h2 := hCompare Q Y nu hY hTy hNu hSmall t.toNNReal f hf hf0 hf1
  rw [Real.coe_toNNReal _ ht.le] at h1 h2
  change |(∫ w,f (X t.toNNReal w) ∂P) - (∫ w,f (Y t.toNNReal w) ∂Q)| ≤ (R:ℝ)*t
  rw [hR]
  have h := abs_sub_le (∫ w,f (X t.toNNReal w) ∂P)
    (∫ w,f (Z t.toNNReal w) ∂Q0) (∫ w,f (Y t.toNNReal w) ∂Q)
  rw [abs_sub_comm (∫ w,f (Z t.toNNReal w) ∂Q0)] at h
  exact h.trans (by nlinarith [add_le_add h1 h2])
