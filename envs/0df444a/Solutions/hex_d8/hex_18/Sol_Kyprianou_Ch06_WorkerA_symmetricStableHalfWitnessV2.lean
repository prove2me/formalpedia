-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.symmetricStableHalfWitnessV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:37:55.939934+00:00
-- url     : https://prove2.me/submissions/ba44b4ae-1d47-4d80-87e3-c04af249ee1c

import Theorems.hex_76.hex_9f.Thm_Kyprianou_Ch06_WorkerA_existsContinuousLinearBrownianDriver
import Theorems.hex_a9.hex_aa.Thm_Kyprianou_Ch06_WorkerA_brownianPassageHalfStableConstructionData
import Theorems.hex_7c.hex_17.Thm_Kyprianou_Ch01_isLevyProcess_realScale
import Theorems.hex_de.hex_46.Thm_Kyprianou_Ch01_independentLevyProductSum
import Theorems.hex_28.hex_1b.Thm_Kyprianou_Ch01_charFun_productSum
import Theorems.hex_76.hex_c9.Thm_Kyprianou_Ch06_WorkerA_brownianPassageSymmetricSqrtPair
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_ea.hex_7d.Thm_Kyprianou_Ch06_WorkerA_monotoneDifferenceBothVariationBounds
import Theorems.hex_d7.hex_0f.Thm_Kyprianou_Ch06_WorkerA_uniformSignedMarginalsForceBothRegular
import Theorems.hex_1f.hex_88.Thm_Kyprianou_Ch06_WorkerA_boundedVariationZeroDriftTripletFromScaledCharLimit
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
theorem solution :
  ∃ (Omega : Type) (m : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := m
      ∃ (P : Measure Omega) (X : NNReal → Omega → Real),
        IsProbabilityMeasure P ∧
        IsRealLevyProcess P X ∧
        (∀ t, Measurable (X t)) ∧
        (∀ (t : NNReal) (theta : Real),
          (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : Complex)) ∂P) =
            Complex.exp (↑(-(t : Real) * (|theta| ^ (1 / 2 : Real))) : Complex)) ∧
        IsRegularFor P X 0 (Set.Ioi 0) ∧
        IsRegularFor P X 0 (Set.Iio 0) ∧
        (∀ᵐ w ∂P, ∀ T : NNReal, ∃ C : Real, 0 ≤ C ∧
          ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
            StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n, |X (times i.succ) w - X (times i.castSucc) w|) ≤ C) ∧
        (∃ (b : Real) (sigma2 : NNReal) (nu : Measure Real),
          IsLevyKhintchineTriplet P X b sigma2 nu ∧ sigma2 = 0 ∧
          (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ ∧
          b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu = 0) := by
  obtain ⟨Omega,m,P,hP,B,hB,hBm,hBc⟩ := WorkerA.existsContinuousLinearBrownianDriver
  letI : MeasurableSpace Omega := m
  letI : IsProbabilityMeasure P := hP
  obtain ⟨T,hT,hm,hnon,hmon,hLap,hchar⟩ :=
    WorkerA.brownianPassageHalfStableConstructionData P B hB hBm hBc
  let U (t : NNReal) (w : Omega) := (1/4 : Real)*T t w
  let V (t : NNReal) (w : Omega) := (-1/4 : Real)*T t w
  let Q := P.prod P
  let X (t : NNReal) (w : Omega × Omega) := U t w.1 + V t w.2
  have hU : IsLevyProcess U P := Kyprianou.Ch01.isLevyProcess_realScale P T (1/4) hT
  have hV : IsLevyProcess V P := Kyprianou.Ch01.isLevyProcess_realScale P T (-1/4) hT
  have hUm (t : NNReal) : Measurable (U t) := (hm t).const_mul _
  have hVm (t : NNReal) : Measurable (V t) := (hm t).const_mul _
  have hX : IsLevyProcess X Q := Kyprianou.Ch01.independentLevyProductSum P P U V hU hV hUm hVm
  have hXm (t : NNReal) : Measurable (X t) :=
    ((hUm t).comp measurable_fst).add ((hVm t).comp measurable_snd)
  have hXs := WorkerA.publishedLevyToChapterSixSource Q X hX hXm
  have hCh (t : NNReal) (xi : Real) : charFun (Q.map (X t)) xi =
      Complex.exp ((-(t : Real)*Real.sqrt |xi| : Real) : Complex) := by
    have hmap : Q.map (X t) = ((P.map (U t)).prod (P.map (V t))).map
        (fun p : Real × Real => p.1+p.2) := by
      rw [Measure.map_prod_map P P (hUm t) (hVm t),
        Measure.map_map (by fun_prop) ((hUm t).prodMap (hVm t))]
      rfl
    letI : IsProbabilityMeasure (P.map (U t)) := Measure.isProbabilityMeasure_map (hUm t).aemeasurable
    letI : IsProbabilityMeasure (P.map (V t)) := Measure.isProbabilityMeasure_map (hVm t).aemeasurable
    rw [hmap,Kyprianou.Ch01.charFun_productSum]
    change charFun (P.map (fun w => (1/4 : Real)*T t w)) xi *
      charFun (P.map (fun w => (-1/4 : Real)*T t w)) xi = _
    rw [charFun_map_mul_comp (hm t).aemeasurable,charFun_map_mul_comp (hm t).aemeasurable,
      hchar,hchar,← Complex.exp_add,
      show (-1/4 : Real)*xi = -((1/4 : Real)*xi) by ring,← mul_add,
      WorkerA.brownianPassageSymmetricSqrtPair]
    have hs : 2*Real.sqrt |(1/4 : Real)*xi| = Real.sqrt |xi| := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0 : Real) ≤ 1/4),Real.sqrt_mul (by norm_num : (0 : Real) ≤ 1/4)]
      have hs4 : Real.sqrt (1/4 : Real) = 1/2 := by
        rw [show (1/4 : Real) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
      rw [hs4]
      ring
    rw [hs]
    congr 1
    push_cast
    ring
  have hBothBV : ∀ᵐ w ∂Q, LocallyBoundedVariationOn (fun t => X t w) univ ∧
      (∀ S : NNReal, ∃ C : Real, 0 ≤ C ∧ ∀ (n : Nat) (times : Fin (n+1) → NNReal),
        StrictMono times → times (Fin.last n) ≤ S →
        (∑ i : Fin n, |X (times i.succ) w-X (times i.castSucc) w|) ≤ C) := by
    have hfst : ∀ᵐ w ∂Q, Monotone (fun t => T t w.1) :=
      (Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)).ae hmon
    have hsnd : ∀ᵐ w ∂Q, Monotone (fun t => T t w.2) :=
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := P)).ae hmon
    filter_upwards [hfst,hsnd] with w hf hg
    have hf' : Monotone (fun t => U t w.1) := fun a b hab =>
      mul_le_mul_of_nonneg_left (hf hab) (by norm_num)
    have hg' : Monotone (fun t => U t w.2) := fun a b hab =>
      mul_le_mul_of_nonneg_left (hg hab) (by norm_num)
    have hh := WorkerA.monotoneDifferenceBothVariationBounds
      (fun t => U t w.1) (fun t => U t w.2) hf' hg'
    have he : (fun t => X t w) = fun t => U t w.1-U t w.2 := by
      funext t
      dsimp [X,U,V]
      ring
    have he' (t : NNReal) : X t w = U t w.1-U t w.2 := congrFun he t
    simpa only [he,he'] using hh
  have hscale (t : NNReal) (ht : 0 < t) :
      Q.map (X t) = Q.map (fun w => ((t : Real)^2)*X 1 w) := by
    letI : IsProbabilityMeasure (Q.map (X t)) := Measure.isProbabilityMeasure_map (hXm t).aemeasurable
    letI : IsProbabilityMeasure (Q.map (fun w => ((t : Real)^2)*X 1 w)) :=
      Measure.isProbabilityMeasure_map ((hXm 1).const_mul _).aemeasurable
    apply Measure.ext_of_charFun
    funext xi
    rw [charFun_map_mul_comp (hXm 1).aemeasurable,hCh,hCh]
    rw [abs_mul,abs_of_nonneg (sq_nonneg (t : Real)),Real.sqrt_mul (sq_nonneg (t : Real)),
      Real.sqrt_sq t.coe_nonneg,NNReal.coe_one,neg_one_mul,neg_mul]
  have hsym : Q.map (X 1) = Q.map (fun w => (-1 : Real)*X 1 w) := by
    letI : IsProbabilityMeasure (Q.map (X 1)) := Measure.isProbabilityMeasure_map (hXm 1).aemeasurable
    letI : IsProbabilityMeasure (Q.map (fun w => (-1 : Real)*X 1 w)) :=
      Measure.isProbabilityMeasure_map ((hXm 1).const_mul _).aemeasurable
    apply Measure.ext_of_charFun
    funext xi
    rw [charFun_map_mul_comp (hXm 1).aemeasurable,hCh,hCh,neg_one_mul,abs_neg]
  have hmassEq : Q {w | 0 < X 1 w} = Q {w | X 1 w < 0} := by
    have h := congrArg (fun mu : Measure Real => mu (Ioi 0)) hsym
    rw [Measure.map_apply (hXm 1) measurableSet_Ioi,
      Measure.map_apply ((hXm 1).const_mul (-1 : Real)) measurableSet_Ioi] at h
    simpa [Set.preimage,neg_one_mul] using h
  have hmassNZ : Q {w | 0 < X 1 w} ≠ 0 := by
    intro hz
    have hn : Q {w | X 1 w < 0} = 0 := hmassEq.symm.trans hz
    have he : {w | X 1 w ≠ 0} = {w | X 1 w < 0} ∪ {w | 0 < X 1 w} := by
      ext w
      exact ne_iff_lt_or_gt
    have hzero : Q {w | X 1 w ≠ 0} = 0 := by
      rw [he]
      have hh := measure_union_le (μ := Q) ({w | X 1 w < 0} : Set (Omega × Omega))
        ({w | 0 < X 1 w} : Set (Omega × Omega))
      rw [hn,hz,add_zero] at hh
      exact le_antisymm hh bot_le
    have hAE : X 1 =ᵐ[Q] fun _ => 0 := by
      rw [Filter.EventuallyEq,ae_iff]
      exact hzero
    have h := hCh 1 1
    rw [Measure.map_congr hAE,Measure.map_const,measure_univ,one_smul] at h
    have hh : (1 : Complex) = Complex.exp (-1 : Complex) := by simpa [charFun_dirac] using h
    have hr : (1 : Real) = Real.exp (-1) := by
      have hn := congrArg norm hh
      simpa [Complex.norm_exp] using hn
    have hn := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : Real) < 0)
    linarith
  have hmpos : 0 < Q.real {w | 0 < X 1 w} :=
    ENNReal.toReal_pos hmassNZ (measure_ne_top Q _)
  have hsigns (t : NNReal) (ht : 0 < t) :
      Q.real {w | 0 < X 1 w} ≤ Q.real {w | 0 < X t w} ∧
      Q.real {w | 0 < X 1 w} ≤ Q.real {w | X t w < 0} := by
    have htp : 0 < (t : Real)^2 := sq_pos_of_pos (NNReal.coe_pos.mpr ht)
    have hpos := congrArg (fun mu : Measure Real => mu (Ioi 0)) (hscale t ht)
    have hneg := congrArg (fun mu : Measure Real => mu (Iio 0)) (hscale t ht)
    rw [Measure.map_apply (hXm t) measurableSet_Ioi,
      Measure.map_apply ((hXm 1).const_mul _) measurableSet_Ioi] at hpos
    rw [Measure.map_apply (hXm t) measurableSet_Iio,
      Measure.map_apply ((hXm 1).const_mul _) measurableSet_Iio] at hneg
    have hp : Q {w | 0 < X t w} = Q {w | 0 < X 1 w} := by
      simpa [Set.preimage,mul_pos_iff_of_pos_left htp] using hpos
    have hn : Q {w | X t w < 0} = Q {w | X 1 w < 0} := by
      simpa [Set.preimage,mul_neg_iff,htp,not_lt_of_ge htp.le] using hneg
    simp only [measureReal_def,hp,hn,← hmassEq,le_refl,and_self]
  have hreg := WorkerA.uniformSignedMarginalsForceBothRegular Q X hXs
    (Q.real {w | 0 < X 1 w}) hmpos hsigns
  let q (n : Nat) : Real := 1/((n : Real)+1)
  have hq (n : Nat) : 0 < q n := by dsimp [q]; positivity
  have hq0 : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let r (n : Nat) : NNReal := (q n^2).toNNReal
  have hrval (n : Nat) : (r n : Real) = q n^2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hr : Tendsto r atTop (𝓝[>] (0 : NNReal)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨NNReal.tendsto_coe.mp ?_,Eventually.of_forall fun n => ?_⟩
    · simpa only [hrval,NNReal.coe_zero,zero_pow (by decide : (2 : Nat) ≠ 0)] using hq0.pow 2
    · exact NNReal.coe_pos.mp (by rw [hrval]; exact sq_pos_of_pos (hq n))
  have hlim (xi : Real) : Tendsto (fun n => charFun
      (Q.map (fun w => X (r n) w/(r n : Real))) xi) atTop (𝓝 1) := by
    have he (n : Nat) : charFun (Q.map (fun w => X (r n) w/(r n : Real))) xi =
        Complex.exp ((-(q n)*Real.sqrt |xi| : Real) : Complex) := by
      simp_rw [div_eq_inv_mul]
      rw [charFun_map_mul_comp (hXm _).aemeasurable,hCh,hrval,abs_mul,
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos (hq n))),
        Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),Real.sqrt_inv,
        Real.sqrt_sq (hq n).le]
      congr 2
      field_simp [ne_of_gt (hq n)]
    simp_rw [he]
    have hqc : Tendsto (fun n => (q n : Complex)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hq0
    have hh := Complex.continuous_exp.continuousAt.tendsto.comp
      (hqc.neg.mul_const (Real.sqrt |xi| : Complex))
    simpa [Function.comp_def] using hh
  refine ⟨Omega × Omega,inferInstance,Q,X,inferInstance,hXs,hXm,?_,hreg.1,hreg.2,?_,?_⟩
  · intro t xi
    have hh := hCh t xi
    rw [charFun_apply_real,integral_map (hXm t).aemeasurable (by fun_prop)] at hh
    rw [← Real.sqrt_eq_rpow]
    convert hh using 1
    congr 1
    funext w
    congr 1
    push_cast
    ring
  · filter_upwards [hBothBV] with w hw using hw.2
  · exact WorkerA.boundedVariationZeroDriftTripletFromScaledCharLimit Q X hX hXm
      (hBothBV.mono fun w hw => hw.1) r hr hlim
