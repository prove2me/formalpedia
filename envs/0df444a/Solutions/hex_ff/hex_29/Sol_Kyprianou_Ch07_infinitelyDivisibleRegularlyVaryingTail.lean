-- Prove2me | solution 1 for Kyprianou.Ch07.infinitelyDivisibleRegularlyVaryingTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:32:09.905591+00:00
-- url     : https://prove2.me/submissions/ffab287e-4f27-4a38-b100-d2f910c4ceac

import Theorems.hex_60.hex_4f.Thm_Kyprianou_Ch07_regularVariationConvolutionAllOrdersRatioTendstoOne
import Theorems.hex_a5.hex_59.Thm_Kyprianou_Ch07_largeJumpNormalisedLawMassOne
import Theorems.hex_64.hex_02.Thm_Kyprianou_Ch07_kestenBoundSubexponentialConvolution
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Mathlib
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Theorems.hex_fb.hex_78.Thm_Kyprianou_Ch07_kestenOnefoldTailRatio
import Theorems.hex_8e.hex_8d.Thm_Kyprianou_Ch07_regularlyVaryingAtInfinity_of_tendsto_ratio_one
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal Topology
set_option autoImplicit false

private theorem supportedCompoundPoissonConvolutionSeriesTransformV1
    (G : Measure Real) [IsProbabilityMeasure G] (hG : G (Iio 0) = 0)
    (lam : Real) (hLam : 0 ≤ lam) :
    ∃ M : Measure Real, IsProbabilityMeasure M ∧ M (Iio 0) = 0 ∧
      (∀ x : Real, 0 < x → (M (Ioi x)).toReal =
        Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
          ((convolutionPower G (n+1)) (Ioi x)).toReal) ∧
      (∀ t : Real, let z := ∫⁻ x : Real, ENNReal.ofReal (Real.exp (t*x)) ∂G
        z ≠ ⊤ → (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂ M) =
          ENNReal.ofReal (Real.exp (lam * (z.toReal-1)))) := by
  let F := convolutionPower G
  have hProb (n : Nat) : IsProbabilityMeasure (F n) := by
    induction n with
    | zero =>
      change IsProbabilityMeasure (Measure.dirac (0 : Real))
      infer_instance
    | succ n ih =>
      letI := ih
      change IsProbabilityMeasure (Measure.map (fun z : Real × Real => z.1 + z.2) ((F n).prod G))
      exact Measure.isProbabilityMeasure_map (measurable_fst.add measurable_snd).aemeasurable
  let w (n : Nat) := Real.exp (-lam) * (lam^n / (n.factorial : Real))
  have hw (n : Nat) : 0 ≤ w n := by dsimp [w]; positivity
  let M := Measure.sum (fun n => ENNReal.ofReal (w n) • F n)
  have hS (z : Real) : HasSum (fun n : Nat => (lam*z)^n / (n.factorial : Real))
      (Real.exp (lam*z)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (lam*z)
  have hW : HasSum w 1 := by
    have h := (hS 1).mul_left (Real.exp (-lam))
    simpa only [w,mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero] using h
  have hMP : IsProbabilityMeasure M := by
    constructor
    rw [show M = _ from rfl,Measure.sum_apply _ MeasurableSet.univ]
    have he (n : Nat) : (ENNReal.ofReal (w n) • F n) univ = ENNReal.ofReal (w n) := by
      letI := hProb n
      simp [Measure.smul_apply]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hW.summable,hW.tsum_eq,ENNReal.ofReal_one]
  have hSup (n : Nat) : (F n) (Iio 0) = 0 := by
    induction n with
    | zero =>
      change Measure.dirac (0:ℝ) (Iio 0) = 0
      rw [Measure.dirac_apply' _ measurableSet_Iio]
      simp
    | succ n ih =>
      let add : ℝ × ℝ → ℝ := fun p => p.1 + p.2
      have hAdd : Measurable add := measurable_fst.add measurable_snd
      change Measure.map add ((F n).prod G) (Iio 0) = 0
      rw [Measure.map_apply hAdd measurableSet_Iio,Measure.prod_apply (hAdd measurableSet_Iio)]
      have he : ∀ᵐ x ∂ F n, 0 ≤ x := by
        apply ae_iff.mpr
        simp only [not_le]
        change (F n) (Iio (0:Real)) = 0
        exact ih
      have hz : ∀ᵐ x ∂ F n, G (Prod.mk x ⁻¹' (add ⁻¹' Iio 0)) = 0 := by
        filter_upwards [he] with x hx
        apply measure_mono_null _ hG
        intro y hy
        change x+y < 0 at hy
        change y < 0
        linarith
      rw [lintegral_congr_ae hz,lintegral_zero]
  have hMsupp : M (Iio 0) = 0 := by
    rw [show M = _ from rfl,Measure.sum_apply _ measurableSet_Iio]
    simp [Measure.smul_apply,hSup]
  refine ⟨M,hMP,hMsupp,?_,?_⟩
  · intro x hx
    let f (n : Nat) := w n * ((F n) (Ioi x)).toReal
    have hFn (n : Nat) : 0 ≤ f n := mul_nonneg (hw n) ENNReal.toReal_nonneg
    have hBound (n : Nat) : f n ≤ w n := by
      letI := hProb n
      have h : ((F n) (Ioi x)).toReal ≤ 1 := by
        simpa using (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : (F n) (Ioi x) ≤ 1))
      exact mul_le_of_le_one_right (hw n) h
    have hfs : Summable f := Summable.of_nonneg_of_le hFn hBound hW.summable
    have hEq : M (Ioi x) = ENNReal.ofReal (∑' n, f n) := by
      rw [show M = _ from rfl,Measure.sum_apply _ measurableSet_Ioi,ENNReal.ofReal_tsum_of_nonneg hFn hfs]
      apply tsum_congr
      intro n
      letI := hProb n
      rw [Measure.smul_apply,smul_eq_mul, show f n = w n * ((F n) (Ioi x)).toReal from rfl,
        ENNReal.ofReal_mul (hw n),ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hf0 : f 0 = 0 := by
      dsimp [f,F,convolutionPower]
      rw [Measure.dirac_apply' _ measurableSet_Ioi]
      have hzero : (0:Real) ∉ Ioi x := fun h => (not_lt_of_gt hx) h
      simp [indicator_of_notMem hzero]
    have hpos : 0 ≤ ∑' n, f n := tsum_nonneg hFn
    rw [hEq,ENNReal.toReal_ofReal hpos,hfs.tsum_eq_zero_add,hf0,zero_add,← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [f,w]
    ring
  · intro t z hz
    let f (x : Real) := ENNReal.ofReal (Real.exp (t*x))
    have hfm : Measurable f := (measurable_const.mul measurable_id).exp.ennreal_ofReal
    have hmul (x y : Real) : f (x+y) = f x * f y := by
      dsimp [f]
      rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hPow : ∀ n : Nat, (∫⁻ x, f x ∂ F n) = z^n := by
      intro n
      induction n with
      | zero =>
        change (∫⁻ x, f x ∂ Measure.dirac (0:Real)) = z^0
        rw [lintegral_dirac,pow_zero]
        simp [f]
      | succ n ih =>
        letI := hProb n
        let g (p : Real × Real) := p.1 + p.2
        have hg : Measurable g := measurable_fst.add measurable_snd
        change (∫⁻ x, f x ∂ Measure.map g ((F n).prod G)) = _
        rw [lintegral_map hfm hg]
        have hfg : Measurable (fun a : Real × Real => f (g a)) := hfm.comp hg
        rw [lintegral_prod _ hfg.aemeasurable]
        change (∫⁻ x, ∫⁻ y, f (x+y) ∂G ∂ F n) = _
        simp_rw [hmul,lintegral_const_mul _ hfm]
        change (∫⁻ x, f x * z ∂ F n) = _
        rw [lintegral_mul_const _ hfm,ih,pow_succ]
    change (∫⁻ x, f x ∂ M) = _
    rw [show M = _ from rfl,lintegral_sum_measure]
    simp_rw [lintegral_smul_measure,smul_eq_mul,hPow]
    let u (n : Nat) := Real.exp (-lam) * ((lam*z.toReal)^n / (n.factorial : Real))
    have hu : HasSum u (Real.exp (-lam) * Real.exp (lam*z.toReal)) := (hS z.toReal).mul_left _
    have he (n : Nat) : ENNReal.ofReal (w n) * z^n = ENNReal.ofReal (u n) := by
      rw [← ENNReal.ofReal_toReal hz,← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (hw n)]
      congr 1
      dsimp [u,w]
      rw [mul_pow]
      ring
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [u]; positivity) hu.summable,hu.tsum_eq,← Real.exp_add]
    congr 2 <;> ring

private theorem finiteNonnegativeIntensityCompoundPoissonTailAndTransformV1
    (nu : Measure Real) [IsFiniteMeasure nu] (hSupp : nu (Iio 0) = 0) :
    let lam := (nu univ).toReal
    let G := (nu univ)⁻¹ • nu
    ∃ M : Measure Real, IsProbabilityMeasure M ∧ M (Iio 0) = 0 ∧
      (0 < lam → ∀ x : Real, 0 < x → (M (Ioi x)).toReal =
        Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
          ((convolutionPower G (n+1)) (Ioi x)).toReal) ∧
      (∀ t : Real, let z := ∫⁻ x : Real, ENNReal.ofReal (Real.exp (t*x)) ∂nu
        z ≠ ⊤ → (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂M) =
          ENNReal.ofReal (Real.exp (z.toReal-lam))) := by
  let a := nu univ
  let lam := a.toReal
  let G := a⁻¹ • nu
  have hat : a ≠ ⊤ := measure_ne_top _ _
  by_cases ha : a = 0
  · have hZ : nu = 0 := by
      apply Measure.ext
      intro S _
      exact le_antisymm (by simpa [a,ha] using (measure_mono (subset_univ S) : nu S ≤ nu univ)) bot_le
    refine ⟨Measure.dirac (0:Real),inferInstance,?_,?_,?_⟩
    · simp [Measure.dirac_apply',measurableSet_Iio]
    · intro h
      exact False.elim ((not_lt_of_ge (show lam ≤ 0 by simp [lam,ha])) h)
    · intro t z _
      rw [lintegral_dirac]
      have hz : z = 0 := by simp [z,hZ]
      change ENNReal.ofReal (Real.exp (t*0)) = ENNReal.ofReal (Real.exp (z.toReal-lam))
      rw [hz,show lam = 0 by simp [lam,ha]]
      simp
  · have hlam : 0 < lam := ENNReal.toReal_pos_iff.mpr ⟨pos_iff_ne_zero.mpr ha,lt_top_iff_ne_top.mpr hat⟩
    haveI : IsProbabilityMeasure G := by
      constructor
      change (a⁻¹ • nu) univ = 1
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.inv_mul_cancel ha hat
    have hS : G (Iio 0) = 0 := by
      change (a⁻¹ • nu) (Iio 0) = _
      rw [Measure.smul_apply,hSupp,smul_eq_mul,mul_zero]
    obtain ⟨M,hM,hMS,hTail,hTrans⟩ := supportedCompoundPoissonConvolutionSeriesTransformV1 G hS lam hlam.le
    refine ⟨M,hM,hMS,fun _ => hTail,?_⟩
    intro t z hz
    let f (x : Real) := ENNReal.ofReal (Real.exp (t*x))
    let q := ∫⁻ x, f x ∂G
    have hq : q = a⁻¹ * z := by
      change (∫⁻ x, f x ∂ a⁻¹ • nu) = a⁻¹ * _
      rw [lintegral_smul_measure]
      rfl
    have hqa : q ≠ ⊤ := by
      rw [hq]
      exact ENNReal.mul_ne_top (by simpa using ENNReal.inv_ne_top.mpr ha) hz
    change (∫⁻ x, f x ∂M) = ENNReal.ofReal (Real.exp (z.toReal-lam))
    have hh := hTrans t hqa
    change (∫⁻ x, f x ∂M) = ENNReal.ofReal (Real.exp (lam * (q.toReal-1))) at hh
    rw [hh,hq,ENNReal.toReal_mul,ENNReal.toReal_inv]
    congr 2
    change lam * (lam⁻¹ * z.toReal - 1) = z.toReal - lam
    field_simp [ne_of_gt hlam]
    <;> ring

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

private theorem nonnegativeLawsWithUniformExponentialMomentTightV1
    (mu : Nat → ProbabilityMeasure Real) (C : ENNReal) (hC : C ≠ ⊤)
    (hSupport : ∀ n, (mu n : Measure Real) (Iio 0) = 0)
    (hMom : ∀ n, (∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂ (mu n : Measure Real)) ≤ C) :
    IsTightMeasureSet {v | ∃ n, (mu n : Measure Real) = v} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro e he
  by_cases htop : e = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => htop ▸ le_top⟩
  have hep : 0 < e.toReal := ENNReal.toReal_pos_iff.mpr ⟨he,lt_top_iff_ne_top.mpr htop⟩
  have hev := Real.tendsto_exp_atTop.eventually_gt_atTop (C.toReal / e.toReal)
  obtain ⟨S,hS⟩ := eventually_atTop.mp hev
  let R := max S 1
  have hR : C.toReal / e.toReal < Real.exp R := hS R (le_max_left _ _)
  refine ⟨Icc 0 R,isCompact_Icc,?_⟩
  rintro v ⟨n,rfl⟩
  let P := (mu n : Measure Real)
  have hComp : (Icc (0:Real) R)ᶜ = Iio 0 ∪ Ioi R := by
    ext x
    simp only [mem_compl_iff,mem_Icc,mem_union,mem_Iio,mem_Ioi,not_and_or,not_le]
  change P (Icc (0:Real) R)ᶜ ≤ e
  rw [hComp]
  have hMoment : ENNReal.ofReal (Real.exp R) * P (Ioi R) ≤ C := by
    calc
      _ = ∫⁻ _ : Real in Ioi R, ENNReal.ofReal (Real.exp R) ∂P := by simp [mul_comm]
      _ ≤ ∫⁻ x : Real in Ioi R, ENNReal.ofReal (Real.exp x) ∂P := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro x hx
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx.le)
      _ ≤ ∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂P := setLIntegral_le_lintegral _ _
      _ ≤ C := hMom n
  have hz : P (Iio 0) = 0 := hSupport n
  apply (measure_union_le _ _).trans
  rw [hz,zero_add]
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) htop).mp
  have hleft := ENNReal.toReal_mono hC hMoment
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg R)] at hleft
  have hright := (div_lt_iff₀ hep).mp hR
  have hle : Real.exp R * (P (Ioi R)).toReal ≤ Real.exp R * e.toReal := by
    apply hleft.trans
    exact hright.le
  by_contra! hn
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hn (Real.exp_pos R))

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem supportedTightLawsAdmitLaplaceLimitWithExponentialBoundV1
    (mu : Nat → ProbabilityMeasure Real) (C : ENNReal) (L : Real → ENNReal)
    (hTight : IsTightMeasureSet {v | ∃ n, (mu n : Measure Real) = v})
    (hSupport : ∀ n, (mu n : Measure Real) (Iio 0) = 0)
    (hMom : ∀ n, (∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂ (mu n : Measure Real)) ≤ C)
    (hLap : ∀ θ : Real, 0 ≤ θ → Tendsto (fun n => ∫⁻ x : Real,
      ENNReal.ofReal (Real.exp (-θ*x)) ∂ (mu n : Measure Real)) atTop (nhds (L θ))) :
    ∃ p : ProbabilityMeasure Real, (p : Measure Real) (Iio 0) = 0 ∧
      (∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂ (p : Measure Real)) ≤ C ∧
      ∀ θ : Real, 0 ≤ θ → (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂ (p : Measure Real)) = L θ := by
  classical
  let B := Set.range mu
  have htR : IsTightMeasureSet {v | ∃ p ∈ B, (p : Measure Real) = v} := by
    convert hTight using 1
    ext v
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨mu n,mem_range_self n,rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet htR
  obtain ⟨p,_,hcl⟩ := hc.exists_mapClusterPt_of_frequently
    (show ∃ᶠ n in atTop, mu n ∈ closure B from
      (Eventually.of_forall fun n => subset_closure (Set.mem_range_self n)).frequently)
  let l := atTop ⊓ Filter.comap mu (nhds p)
  haveI : l.NeBot := by
    apply Filter.inf_neBot_iff.mpr
    intro s hs t ht
    obtain ⟨v,hv,hvt⟩ := Filter.mem_comap.mp ht
    have hf := (mapClusterPt_iff_frequently.mp hcl v hv).and_eventually hs
    obtain ⟨n,hn,hsn⟩ := hf.exists
    exact ⟨n,hsn,hvt hn⟩
  have hl : l ≤ atTop := inf_le_left
  have hp : Tendsto mu l (nhds p) := Filter.map_le_iff_le_comap.mpr inf_le_right
  have hpS : (p : Measure Real) (Iio 0) = 0 := by
    apply le_antisymm _ bot_le
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp
      (isOpen_Iio : IsOpen (Iio (0:Real)))
    change (p : Measure Real) (Iio (0:Real)) ≤ 0
    simpa only [hSupport,liminf_const] using h
  have hWeak := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hp
  have mkBCF (g : Real → NNReal) (hg : Continuous g) (b : NNReal) (hb : ∀ x, g x ≤ b) :
      ∃ f : BoundedContinuousFunction Real NNReal, ∀ x, f x = g x := by
    refine ⟨BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (2*(b:Real)) ?_,fun _ => rfl⟩
    intro x y
    change dist ((g x):Real) ((g y):Real) ≤ 2*(b:Real)
    rw [Real.dist_eq]
    have hx : ((g x):Real) ≤ (b:Real) := hb x
    have hy : ((g y):Real) ≤ (b:Real) := hb y
    exact abs_le.mpr ⟨by linarith [NNReal.coe_nonneg (g x)],by linarith [NNReal.coe_nonneg (g y)]⟩
  refine ⟨p,hpS,?_,?_⟩
  · let f (n : Nat) (x : Real) := min ((n : ENNReal)) (ENNReal.ofReal (Real.exp x))
    have hf (n : Nat) : Measurable (f n) := measurable_const.min
      (Real.continuous_exp.measurable.ennreal_ofReal)
    have hmon : Monotone f := fun n m hnm x => min_le_min (by exact_mod_cast hnm) le_rfl
    have hSup (x : Real) : (⨆ n, f n x) = ENNReal.ofReal (Real.exp x) := by
      apply le_antisymm (iSup_le (fun _ => min_le_right _ _))
      obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp x)
      have ht : ENNReal.ofReal (Real.exp x) ≤ (n:ENNReal) := by
        exact_mod_cast (ENNReal.ofReal_le_ofReal hn.le)
      exact (show ENNReal.ofReal (Real.exp x) ≤ f n x by dsimp [f]; rw [min_eq_right ht]).trans
        (le_iSup (fun j => f j x) n)
    simp_rw [← hSup]
    rw [lintegral_iSup hf hmon]
    apply iSup_le
    intro n
    let g (x : Real) := (min (n:Real) (Real.exp x)).toNNReal
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hgb (x : Real) : g x ≤ (n : NNReal) := by
      dsimp [g]
      exact Real.toNNReal_le_iff_le_coe.mpr (by simpa using min_le_left (n:Real) (Real.exp x))
    obtain ⟨bc,hbc⟩ := mkBCF g hg n hgb
    have hEq (x : Real) : (bc x : ENNReal) = f n x := by
      rw [hbc]
      change ENNReal.ofReal (min (n:Real) (Real.exp x)) = _
      simp [f,ENNReal.ofReal_min]
    have ht := hWeak bc
    simp_rw [hEq] at ht
    apply le_of_tendsto ht
    exact Eventually.of_forall (fun j => (lintegral_mono (fun x => min_le_right _ _)).trans (hMom j))
  · intro θ hθ
    let g (x : Real) := (Real.exp (-θ * max x 0)).toNNReal
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hgb (x : Real) : g x ≤ 1 := by
      apply Real.toNNReal_le_iff_le_coe.mpr
      rw [NNReal.coe_one,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (le_max_right _ _)
    obtain ⟨bc,hbc⟩ := mkBCF g hg 1 hgb
    have hEq (v : Measure Real) (hv : v (Iio 0) = 0) :
        (∫⁻ x, (bc x : ENNReal) ∂v) = ∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂v := by
      have hv' : ∀ᵐ x ∂v, 0 ≤ x := by
        apply ae_iff.mpr
        simp only [not_le]
        change v (Iio (0:Real)) = 0
        exact hv
      apply lintegral_congr_ae
      filter_upwards [hv'] with x hx
      rw [hbc]
      change ENNReal.ofReal (Real.exp (-θ * max x 0)) = _
      rw [max_eq_left hx]
    have ht := hWeak bc
    change Tendsto _ l (nhds (∫⁻ x, (bc x : ENNReal) ∂ (p : Measure Real))) at ht
    rw [hEq _ hpS] at ht
    have ht' := ht.congr (fun n => hEq _ (hSupport n))
    exact tendsto_nhds_unique ht' ((hLap θ hθ).mono_left hl)

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

private theorem boundedSmallJumpExponentialIncrementsV1
    (theta x : Real) (hTheta : 0 ≤ theta) (hX : 0 ≤ x) (hOne : x ≤ 1) :
    0 ≤ Real.exp x - 1 ∧ Real.exp x - 1 ≤ Real.exp 1 * x ∧
      0 ≤ 1 - Real.exp (-theta*x) ∧ 1 - Real.exp (-theta*x) ≤ theta*x := by
  have hE := Real.add_one_le_exp (-x)
  have hEN := Real.exp_pos x
  have hh := mul_le_mul_of_nonneg_right hE hEN.le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  have h1 : Real.exp x - 1 ≤ Real.exp x * x := by nlinarith
  have h2 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hOne
  have ht : -theta*x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hTheta) hX
  have ht1 := Real.add_one_le_exp (-theta*x)
  exact ⟨sub_nonneg.mpr (Real.one_le_exp_iff.mpr hX),
    h1.trans (mul_le_mul_of_nonneg_right h2 hX),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr ht),by linarith⟩

private theorem supportedBoundedJumpExponentIntegralV1
    (nu : Measure Real) [IsFiniteMeasure nu]
    (hNu : ∀ᵐ x ∂nu, x ∈ Icc (0:Real) 1) (t : Real) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂nu) ≠ ⊤ ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂nu).toReal - (nu univ).toReal =
        ∫ x, (Real.exp (t*x)-1) ∂nu := by
  have hf : Measurable (fun x : Real => Real.exp (t*x)) := (measurable_const.mul measurable_id).exp
  have hi : Integrable (fun x : Real => Real.exp (t*x)) nu := by
    apply Integrable.of_bound (C := Real.exp |t|) hf.aestronglyMeasurable
    filter_upwards [hNu] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self (t*x)).trans (by rw [abs_mul,abs_of_nonneg hx.1]; exact mul_le_of_le_one_right (abs_nonneg _) hx.2)
  have he : ∀ᵐ x ∂nu, 0 ≤ Real.exp (t*x) := Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hfin : (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂nu) ≠ ⊤ := by
    have hn := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hn
    exact (lt_top_iff_ne_top.mp (by simpa only [Real.enorm_eq_ofReal (Real.exp_nonneg _)] using hn))
  refine ⟨hfin,?_⟩
  rw [← integral_eq_lintegral_of_nonneg_ae he hf.aestronglyMeasurable,integral_sub hi (integrable_const 1)]
  simp
  rfl

private theorem boundedPositiveJumpIntensityLaplaceLawV1
    (nu : Measure Real) (hSupp : ∀ᵐ x ∂nu, x ∈ Ioc (0:Real) 1)
    (hi : Integrable (fun x : Real => x) nu) :
    ∃ P : ProbabilityMeasure Real, (P : Measure Real) (Iio 0) = 0 ∧
      (∫⁻ x : Real, ENNReal.ofReal (Real.exp x) ∂ (P : Measure Real)) < ⊤ ∧
      ∀ θ : Real, 0 ≤ θ → (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂ (P : Measure Real)) =
        ENNReal.ofReal (Real.exp (∫ x : Real, (Real.exp (-θ*x)-1) ∂nu)) := by
  let c (n : Nat) : Real := 1 / ((n : Real)+1)
  let U (n : Nat) : Set Real := Ioi (c n)
  let nuN (n : Nat) := nu.restrict (U n)
  have hcp (n : Nat) : 0 < c n := by dsimp [c]; positivity
  have hUm (n : Nat) : MeasurableSet (U n) := measurableSet_Ioi
  have hIN : (∫⁻ x : Real, ENNReal.ofReal x ∂nu) < ⊤ := by
    have hh := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hh
    have he : (fun x : Real => ‖x‖ₑ) =ᵐ[nu] (fun x : Real => ENNReal.ofReal x) := by
      filter_upwards [hSupp] with x hx
      exact Real.enorm_eq_ofReal hx.1.le
    rwa [lintegral_congr_ae he] at hh
  have hF (n : Nat) : IsFiniteMeasure (nuN n) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    have hle : ENNReal.ofReal (c n) * nu (U n) ≤ ∫⁻ x : Real, ENNReal.ofReal x ∂nu := by
      calc
        _ = ∫⁻ _ : Real in U n, ENNReal.ofReal (c n) ∂nu := by simp [mul_comm]
        _ ≤ ∫⁻ x : Real in U n, ENNReal.ofReal x ∂nu := by
          apply setLIntegral_mono' (hUm n)
          intro x hx
          exact ENNReal.ofReal_le_ofReal (show c n < x from hx).le
        _ ≤ _ := setLIntegral_le_lintegral _ _
    by_contra! hn
    have ht : nu (U n) = ⊤ := top_le_iff.mp hn
    rw [ht,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (hcp n)))] at hle
    exact not_le_of_gt hIN hle
  have hNS (n : Nat) : ∀ᵐ x ∂ nuN n, x ∈ Icc (0:Real) 1 := by
    filter_upwards [ae_restrict_of_ae (s := U n) hSupp] with x hx
    exact ⟨hx.1.le,hx.2⟩
  have hNuZ (n : Nat) : nuN n (Iio 0) = 0 := by
    have he : ∀ᵐ x ∂ nuN n, 0 ≤ x := (hNS n).mono (fun _ hx => hx.1)
    have hh := ae_iff.mp he
    simpa [Iio] using hh
  have hCP (n : Nat) : ∃ P : ProbabilityMeasure Real, (P : Measure Real) (Iio 0) = 0 ∧
      (∀ t : Real, (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂ (P : Measure Real)) =
        ENNReal.ofReal (Real.exp (∫ x, (Real.exp (t*x)-1) ∂nuN n))) := by
    letI := hF n
    obtain ⟨M,hP,hMZ,_,hTransform⟩ :=
      finiteNonnegativeIntensityCompoundPoissonTailAndTransformV1 (nuN n) (hNuZ n)
    refine ⟨⟨M,hP⟩,hMZ,?_⟩
    intro t
    obtain ⟨hf,he⟩ := supportedBoundedJumpExponentIntegralV1 (nuN n) (hNS n) t
    exact (hTransform t hf).trans (congrArg (fun y : Real => ENNReal.ofReal (Real.exp y)) he)
  choose P hPZ hPTransform using hCP
  let K : ENNReal := ENNReal.ofReal (Real.exp (Real.exp 1 * ∫ x : Real, x ∂nu))
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMom (n : Nat) : (∫⁻ x, ENNReal.ofReal (Real.exp x) ∂ (P n : Measure Real)) ≤ K := by
    have he := hPTransform n 1
    simp only [one_mul] at he
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [← integral_indicator (hUm n),← integral_const_mul]
    have hg : Measurable (fun x : Real => Real.exp x - 1) := Real.continuous_exp.measurable.sub measurable_const
    have hiG : Integrable (fun x : Real => Real.exp x - 1) nu := by
      apply (hi.const_mul (Real.exp 1)).mono' hg.aestronglyMeasurable
      filter_upwards [hSupp] with x hx
      obtain ⟨h₁,h₂,_,_⟩ := boundedSmallJumpExponentialIncrementsV1 0 x (by norm_num) hx.1.le hx.2
      rwa [Real.norm_eq_abs,abs_of_nonneg h₁]
    apply integral_mono_ae (hiG.indicator (hUm n)) (hi.const_mul (Real.exp 1))
    filter_upwards [hSupp] with x hx
    by_cases hxU : x ∈ U n
    · rw [indicator_of_mem hxU]
      exact (boundedSmallJumpExponentialIncrementsV1 0 x (by norm_num) hx.1.le hx.2).2.1
    · rw [indicator_of_notMem hxU]
      exact mul_nonneg (Real.exp_nonneg _) hx.1.le
  let L (θ : Real) := ENNReal.ofReal (Real.exp (∫ x : Real, (Real.exp (-θ*x)-1) ∂nu))
  have hL (θ : Real) (hθ : 0 ≤ θ) : Tendsto (fun n => ∫⁻ x : Real,
      ENNReal.ofReal (Real.exp (-θ*x)) ∂ (P n : Measure Real)) atTop (nhds (L θ)) := by
    let f (x : Real) := Real.exp (-θ*x)-1
    have hf : Measurable f := (measurable_const.mul measurable_id).exp.sub measurable_const
    have hDom (x : Real) (hx : x ∈ Ioc (0:Real) 1) : ‖f x‖ ≤ θ*x := by
      obtain ⟨_,_,ha,hb⟩ := boundedSmallJumpExponentialIncrementsV1 θ x hθ hx.1.le hx.2
      rw [Real.norm_eq_abs,abs_of_nonpos (show f x ≤ 0 by dsimp [f]; linarith)]
      dsimp [f]
      linarith
    have hlim : Tendsto (fun n => ∫ x, (U n).indicator f x ∂nu) atTop
        (nhds (∫ x, f x ∂nu)) := by
      apply tendsto_integral_of_dominated_convergence (fun x => θ*x)
        (fun n => (hf.indicator (hUm n)).aestronglyMeasurable) (hi.const_mul θ)
      · intro n
        filter_upwards [hSupp] with x hx
        by_cases h : x ∈ U n
        · rw [indicator_of_mem h]
          exact hDom x hx
        · rw [indicator_of_notMem h,norm_zero]
          exact mul_nonneg hθ hx.1.le
      · filter_upwards [hSupp] with x hx
        have hct : Tendsto c atTop (nhds (0:Real)) := tendsto_one_div_add_atTop_nhds_zero_nat
        have he := hct.eventually_lt_const hx.1
        apply (tendsto_const_nhds (x := f x)).congr'
        filter_upwards [he] with n hn
        exact (indicator_of_mem (show x ∈ U n from hn) f).symm
    simp_rw [integral_indicator (hUm _)] at hlim
    have hExp := hlim.rexp
    have hOf := (ENNReal.continuous_ofReal.tendsto _).comp hExp
    exact hOf.congr (fun n => (hPTransform n (-θ)).symm)
  have htight := nonnegativeLawsWithUniformExponentialMomentTightV1 P K hK hPZ hMom
  obtain ⟨p,hpZ,hpM,hpL⟩ := supportedTightLawsAdmitLaplaceLimitWithExponentialBoundV1 P K L htight hPZ hMom hL
  exact ⟨p,hpZ,lt_of_le_of_lt hpM (lt_top_iff_ne_top.mpr hK),hpL⟩


open Filter
open scoped Topology
set_option autoImplicit false

private theorem poissonPositiveCountWeightedRatioLimitV1
    (lam B C : Real) (hLam : 0 ≤ lam) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (f : Real → Nat → Real)
    (hLimits : ∀ n : Nat, Tendsto (fun x => f x n) atTop (nhds ((n : Real)+1)))
    (hDom : ∀ᶠ x : Real in atTop, ∀ n : Nat, |f x n| ≤ C * B^(n+1)) :
    Tendsto (fun x : Real =>
      Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) * f x n)
      atTop (nhds lam) := by
  let q (n : Nat) := lam^(n+1) / ((n+1).factorial : Real)
  have hq (n : Nat) : 0 ≤ q n := by dsimp [q]; positivity
  have hs : Summable (fun n : Nat => q n * (C * B^(n+1))) := by
    have hh := (Real.summable_pow_div_factorial (lam * B)).mul_left C
    have hs' := (summable_nat_add_iff (f := fun n : Nat => C * ((lam * B)^n / (n.factorial : Real))) 1).2 hh
    refine hs'.congr ?_
    intro n
    dsimp [q]
    rw [mul_pow]
    ring
  have hsum : Tendsto (fun x : Real => ∑' n : Nat, q n * f x n) atTop
      (nhds (∑' n : Nat, q n * ((n : Real)+1))) := by
    apply tendsto_tsum_of_dominated_convergence hs
      (fun n => (hLimits n).const_mul (q n))
    filter_upwards [hDom] with x hx
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hq n)]
    exact mul_le_mul_of_nonneg_left (hx n) (hq n)
  have hsen (n : Nat) : q n * ((n : Real)+1) = lam * (lam^n / (n.factorial : Real)) := by
    dsimp [q]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have hn : (n.factorial : Real) ≠ 0 := by positivity
    have hn' : (n : Real)+1 ≠ 0 := by positivity
    field_simp [hn,hn']
    <;> ring
  have hv : (∑' n : Nat, q n * ((n : Real)+1)) = lam * Real.exp lam := by
    simp_rw [hsen,tsum_mul_left]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hlim := hsum.const_mul (Real.exp (-lam))
  rw [hv] at hlim
  have he : Real.exp (-lam) * (lam * Real.exp lam) = lam := by
    calc
      _ = lam * (Real.exp (-lam) * Real.exp lam) := by ring
      _ = lam := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  simpa only [he] using hlim

open MeasureTheory Set Kyprianou.Ch07
open scoped ENNReal

private theorem compoundPoissonTailRatioFromConvolutionEnvelopeV1
    (G : Measure Real) [IsProbabilityMeasure G] (M : Measure Real)
    (lam C B : Real) (hLam : 0 < lam) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hPos : ∀ x : Real, 0 < x → 0 < G (Set.Ioi x))
    (hConv : ∀ n : Nat, 2 ≤ n → Tendsto (fun x : Real =>
      ((convolutionPower G n) (Set.Ioi x)).toReal /
      ((n : Real) * (G (Set.Ioi x)).toReal)) atTop (nhds (1 : Real)))
    (hEnvelope : ∀ n : Nat, 1 ≤ n → ∀ x : Real, 0 < x →
       ((convolutionPower G n) (Set.Ioi x)).toReal / (G (Set.Ioi x)).toReal ≤ C * B^n)
    (hSeries : ∀ x : Real, 0 < x → (M (Set.Ioi x)).toReal =
      Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
        ((convolutionPower G (n+1)) (Set.Ioi x)).toReal) :
    Tendsto (fun x : Real => (M (Set.Ioi x)).toReal /
      (lam * (G (Set.Ioi x)).toReal)) atTop (nhds (1 : Real)) := by
  let f (x : Real) (n : Nat) := ((convolutionPower G (n+1)) (Set.Ioi x)).toReal /
    (G (Set.Ioi x)).toReal
  have hTail (x : Real) (hx : 0 < x) : 0 < (G (Set.Ioi x)).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hPos x hx, measure_lt_top _ _⟩
  have hlim (n : Nat) : Tendsto (fun x => f x n) atTop (nhds ((n : Real)+1)) := by
    cases n with
    | zero =>
      have h₀ : Tendsto (fun _ : Real => (1 : Real)) atTop (nhds 1) := tendsto_const_nhds
      have hh : Tendsto (fun x => f x 0) atTop (nhds (1 : Real)) := by
        apply h₀.congr'
        filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
        symm
        exact kestenOnefoldTailRatio G hPos x hx
      simpa using hh
    | succ n =>
      have hh := (hConv (n+1+1) (by omega)).const_mul ((n+1+1 : Nat) : Real)
      rw [mul_one] at hh
      push_cast at hh
      push_cast
      apply hh.congr'
      filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      dsimp [f]
      push_cast
      have hn : (n:Real)+1+1 ≠ 0 := by positivity
      field_simp [hn,ne_of_gt (hTail x hx)]
  have hdom : ∀ᶠ x : Real in atTop, ∀ n, |f x n| ≤ C * B^(n+1) := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    intro n
    rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact hEnvelope (n+1) (by omega) x hx
  have hh := poissonPositiveCountWeightedRatioLimitV1 lam B C hLam.le hB hC f hlim hdom
  have hs := hh.div_const lam
  rw [div_self (ne_of_gt hLam)] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
  rw [hSeries x hx]
  simp only [f,div_eq_mul_inv]
  have eqt :
      (∑' n : Nat, (lam^(n+1) * ((n+1).factorial : Real)⁻¹) *
        (((convolutionPower G (n+1)) (Set.Ioi x)).toReal * (G (Set.Ioi x)).toReal⁻¹))
      = (∑' n : Nat, (lam^(n+1) * ((n+1).factorial : Real)⁻¹) *
        ((convolutionPower G (n+1)) (Set.Ioi x)).toReal) * (G (Set.Ioi x)).toReal⁻¹ := by
    rw [← tsum_mul_right]
    exact tsum_congr (fun _ => by ring)
  rw [eqt,mul_inv_rev]
  ring

open Filter Set
open scoped Topology
set_option autoImplicit false

private theorem monotoneRegularVariationPolynomialLowerBoundV1
    (R : Real → Real) (rho : Real)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → R y ≤ R x) :
    ∃ (k : Nat) (C : Real), 0 < C ∧ ∀ᶠ x : Real in atTop, C ≤ R x * x ^ k := by
  classical
  obtain ⟨hP,hscale⟩ := hR
  let c : Real := (2:Real)^rho / 2
  have hpow : 0 < (2:Real)^rho := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < c := div_pos hpow (by norm_num)
  have hlt : c < (2:Real)^rho := by dsimp [c]; linarith
  have hE := (hscale 2 (by norm_num)).eventually (Ioi_mem_nhds hlt)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hE
  let T := max T₀ 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt c⁻¹ (show (1:Real)<2 by norm_num)
  have hkC : 1 ≤ (2:Real)^k * c := ((inv_le_iff_one_le_mul₀ hc).mp hk.le)
  let Q (x : Real) := R x * x^k
  have hStep (x : Real) (hx : T ≤ x) : Q x ≤ Q (2*x) := by
    have hxp : 0 < x := hT.trans_le hx
    have hr := hT₀ x ((le_max_left _ _).trans hx)
    have hr' : c * R x ≤ R (2*x) := ((lt_div_iff₀ (hP x hxp)).mp hr).le
    have hp : 0 ≤ Q x := mul_nonneg (hP x hxp).le (pow_nonneg hxp.le _)
    calc
      Q x = 1 * Q x := by simp
      _ ≤ ((2:Real)^k*c) * Q x := mul_le_mul_of_nonneg_right hkC hp
      _ = (c * R x) * (2*x)^k := by dsimp [Q]; rw [mul_pow]; ring
      _ ≤ Q (2*x) := mul_le_mul_of_nonneg_right hr' (pow_nonneg (by positivity) _)
  let u (n : Nat) := T * (2:Real)^n
  have huT (n : Nat) : T ≤ u n := by
    dsimp [u]
    exact le_mul_of_one_le_right hT.le (one_le_pow₀ (by norm_num))
  have hqu (n : Nat) : Q T ≤ Q (u n) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hs : u (n+1) = 2*u n := by simp only [u,pow_succ]; ring
      rw [hs]
      exact ih.trans (hStep (u n) (huT n))
  refine ⟨k,Q T / (2:Real)^k,div_pos (mul_pos (hP T hT) (pow_pos hT _)) (by positivity),?_⟩
  filter_upwards [eventually_gt_atTop T] with x hx
  have hxp : 0 < x := hT.trans hx
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (x/T) (show (1:Real)<2 by norm_num)
  have hex : ∃ n, x ≤ u n := by
    refine ⟨m,?_⟩
    simpa [u,mul_comm] using (div_le_iff₀ hT).mp hm.le
  let n := Nat.find hex
  have hun : x ≤ u n := Nat.find_spec hex
  have hn : n ≠ 0 := by
    intro he
    have hc : x ≤ T := by simpa [he,u] using hun
    exact (not_le_of_gt hx) hc
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hix : u i < x := by
    apply lt_of_not_ge
    apply Nat.find_min hex
    change i < n
    omega
  have hub : u n ≤ 2*x := by
    rw [hi]
    change T * (2:Real)^(i+1) ≤ 2*x
    rw [pow_succ,← mul_assoc]
    nlinarith [show u i = T * (2:Real)^i from rfl]
  have hmul : Q T ≤ (R x * x^k) * (2:Real)^k := by
    calc
      Q T ≤ Q (u n) := hqu n
      _ ≤ R x * (2*x)^k := by
        apply mul_le_mul (hMon x (u n) hxp hun)
          (pow_le_pow_left₀ (hT.le.trans (huT n)) hub k)
        · positivity
        · exact (hP x hxp).le
      _ = _ := by rw [mul_pow]; ring
  exact (div_le_iff₀ (by positivity : 0 < (2:Real)^k)).mpr hmul

private theorem exponentialTailNegligibleAgainstMonotoneRegularVariationV1
    (R L : Real → Real) (rho D b : Real) (hD : 0 ≤ D) (hb : 0 < b)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → R y ≤ R x)
    (hL : ∀ x : Real, 0 < x → 0 ≤ L x ∧ L x ≤ D * Real.exp (-b*x)) :
    ∀ s : Real, 0 < s → s < 1 →
      Tendsto (fun x : Real => L ((1-s)*x) / R x) atTop (nhds (0 : Real)) := by
  intro s hs hsl
  obtain ⟨k,C,hC,hCev⟩ := monotoneRegularVariationPolynomialLowerBoundV1 R rho hR hMon
  let q := b * (1-s)
  have hq : 0 < q := mul_pos hb (sub_pos.mpr hsl)
  have hscale : Tendsto (fun x : Real => q*x) atTop atTop := by
    simpa using tendsto_id.const_mul_atTop hq
  have hExp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hscale).const_mul (D/(C*q^k))
  rw [mul_zero] at hExp
  have hUpperLim : Tendsto (fun x : Real => (D/C) * (x^k * Real.exp (-q*x))) atTop (nhds 0) := by
    apply hExp.congr
    intro x
    change (D/(C*q^k)) * ((q*x)^k * Real.exp (-(q*x))) =
      (D/C) * (x^k * Real.exp (-q*x))
    have hPow : (q*x)^k = q^k*x^k := mul_pow _ _ _
    rw [hPow]
    have hCancel (a p e : ℝ) (hp : p ≠ 0) :
        D / (C*p) * (p*a*e) = (D/C) * (a*e) := by
      field_simp [ne_of_gt hC,hp]
      <;> ring
    simpa only [neg_mul] using hCancel (x^k) (q^k) (Real.exp (-(q*x)))
      (pow_ne_zero _ (ne_of_gt hq))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperLim
  · filter_upwards [eventually_gt_atTop (0:Real)] with x hx
    exact div_nonneg (hL _ (mul_pos (sub_pos.mpr hsl) hx)).1 (hR.1 x hx).le
  · filter_upwards [hCev,eventually_gt_atTop (0:Real)] with x hCx hx
    have hLx := hL _ (mul_pos (sub_pos.mpr hsl) hx)
    have hRpos := hR.1 x hx
    have hRec : 1 / R x ≤ x^k / C := by
      apply (le_div_iff₀ hC).mpr
      rw [div_mul_eq_mul_div,one_mul]
      exact (div_le_iff₀ hRpos).mpr (by simpa [mul_comm] using hCx)
    calc
      L ((1-s)*x) / R x ≤ (D * Real.exp (-b*((1-s)*x))) / R x :=
        div_le_div_of_nonneg_right hLx.2 hRpos.le
      _ = (D * Real.exp (-q*x)) * (1 / R x) := by
        congr 3 <;> simp only [q,div_eq_mul_inv,one_mul] <;> ring
      _ ≤ (D * Real.exp (-q*x)) * (x^k / C) :=
        mul_le_mul_of_nonneg_left hRec (mul_nonneg hD (Real.exp_pos _).le)
      _ = (D/C) * (x^k * Real.exp (-q*x)) := by ring

private theorem regularlyVaryingTailSandwichWithNegligibleRemainderV1
    (R A L H : Real → Real) (rho : Real)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hA : Tendsto (fun x : Real => A x / R x) atTop (nhds (1 : Real)))
    (hL : ∀ s : Real, 0 < s → s < 1 →
      Tendsto (fun x : Real => L ((1-s)*x) / R x) atTop (nhds (0 : Real)))
    (hLo : ∀ᶠ x : Real in atTop, A x ≤ H x)
    (hHi : ∀ s : Real, 0 < s → s < 1 →
      ∀ᶠ x : Real in atTop, H x ≤ A (s*x) + L ((1-s)*x)) :
    Tendsto (fun x : Real => H x / R x) atTop (nhds (1 : Real)) := by
  obtain ⟨hRp,hRs⟩ := hR
  apply tendsto_order.2
  constructor
  · intro a ha
    have h := hA.eventually (Ioi_mem_nhds ha)
    filter_upwards [h,hLo,eventually_gt_atTop (0 : Real)] with x hx hlox hxpos
    exact (show a < A x / R x from hx).trans_le (div_le_div_of_nonneg_right hlox (hRp x hxpos).le)
  · intro b hb
    have hc : ContinuousAt (fun s : ℝ => s ^ rho) 1 := by
      apply Real.continuousAt_rpow_const
      norm_num
    have hNear : {s : Real | s ^ rho < b} ∈ nhds (1 : Real) := by
      have hc' : Tendsto (fun s : ℝ => s ^ rho) (nhds 1) (nhds ((1:ℝ)^rho)) := hc
      have he : (1:ℝ)^rho < b := by simpa using hb
      exact hc'.eventually (Iio_mem_nhds he)
    obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hNear
    let delta := min (e/2) (1/2 : Real)
    have hdp : 0 < delta := lt_min (by linarith) (by norm_num)
    have hdhalf : delta ≤ 1/2 := min_le_right _ _
    let s := 1 - delta
    have hsp : 0 < s := by dsimp [s]; linarith
    have hsl : s < 1 := by dsimp [s]; linarith
    have hsb : s ^ rho < b := by
      apply hball
      change dist s 1 < e
      rw [Real.dist_eq]
      have hh : s - 1 = -delta := by dsimp [s]; ring
      rw [hh,abs_neg,abs_of_pos hdp]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hs : Tendsto (fun x : Real => s * x) atTop atTop := by
      simpa using tendsto_id.const_mul_atTop hsp
    have ha := (hA.comp hs).mul (hRs s hsp)
    rw [one_mul] at ha
    have hscaled : Tendsto (fun x => A (s*x) / R x) atTop (nhds (s ^ rho)) := by
      apply ha.congr'
      filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      change (A (s*x) / R (s*x)) * (R (s*x) / R x) = A (s*x) / R x
      field_simp [ne_of_gt (hRp _ (mul_pos hsp hx)),ne_of_gt (hRp x hx)]
    have hsum := hscaled.add (hL s hsp hsl)
    rw [add_zero] at hsum
    have hE := hsum.eventually_lt_const hsb
    filter_upwards [hE,hHi s hsp hsl,eventually_gt_atTop (0 : Real)] with x hEx hx hxp
    calc
      H x / R x ≤ (A (s*x) + L ((1-s)*x)) / R x :=
        div_le_div_of_nonneg_right hx (hRp x hxp).le
      _ = A (s*x) / R x + L ((1-s)*x) / R x := add_div _ _ _
      _ < b := hEx

open MeasureTheory Kyprianou.Ch07
open scoped ENNReal
private theorem nonnegativeSumTailRegularVariationWithLightRemainderV1
    {W : Type} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (X Y : W → Real) (R : Real → Real) (rho D b : Real) (hD : 0 ≤ D) (hb : 0 < b)
    (hY : ∀ᵐ w ∂ P, 0 ≤ Y w)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hRMon : ∀ x y : Real, 0 < x → x ≤ y → R y ≤ R x)
    (hA : Tendsto (fun x : Real => (P {w | x < X w}).toReal / R x) atTop (nhds (1 : Real)))
    (hB : ∀ x : Real, 0 < x → (P {w | x < Y w}).toReal ≤ D * Real.exp (-b*x)) :
    (Tendsto (fun x : Real => (P {w | x < X w + Y w}).toReal / R x) atTop (nhds (1 : Real))) ∧
      Kyprianou.Ch05.RegularlyVaryingAtInfinity (fun x : Real => (P {w | x < X w + Y w}).toReal) rho := by
  let A (x : Real) := (P {w | x < X w}).toReal
  let B (x : Real) := (P {w | x < Y w}).toReal
  let H (x : Real) := (P {w | x < X w + Y w}).toReal
  have hLo (x : Real) : A x ≤ H x := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hY] with w hw
    intro h
    change x < X w at h
    change x < X w + Y w
    linarith
  have hHi (s x : Real) : H x ≤ A (s*x) + B ((1-s)*x) := by
    let U : Set W := {w | s*x < X w}
    let V : Set W := {w | (1-s)*x < Y w}
    have hSub : {w | x < X w + Y w} ⊆ U ∪ V := by
      intro w hw
      by_contra! h
      have hX : X w ≤ s*x := le_of_not_gt (fun hlt => h (Or.inl hlt))
      have hY' : Y w ≤ (1-s)*x := le_of_not_gt (fun hlt => h (Or.inr hlt))
      change x < X w + Y w at hw
      nlinarith
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P U,measure_ne_top P V⟩)
      ((measure_mono hSub).trans (measure_union_le U V))
    rw [ENNReal.toReal_add (measure_ne_top P U) (measure_ne_top P V)] at hh
    exact hh
  have hNeg := exponentialTailNegligibleAgainstMonotoneRegularVariationV1 R B rho D b hD hb
    hR hRMon (fun x hx => ⟨ENNReal.toReal_nonneg,hB x hx⟩)
  have hr := regularlyVaryingTailSandwichWithNegligibleRemainderV1 R A B H rho
    hR hA hNeg (Eventually.of_forall hLo) (fun s _ _ => Eventually.of_forall (hHi s))
  have hH (x : Real) (hx : 0 < x) : 0 < H x := by
    have he : ∀ᶠ y : Real in atTop, (0 : Real) < A y / R y := hA.eventually (Ioi_mem_nhds zero_lt_one)
    obtain ⟨T,hT⟩ := eventually_atTop.mp he
    let y := max T x
    have hy : x ≤ y := le_max_right _ _
    have hp : 0 < A y := (div_pos_iff.mp (hT y (le_max_left _ _))).resolve_right
      (fun h => (not_lt_of_ge (hR.1 y (hx.trans_le hy)).le) h.2) |>.1
    have hh : H y ≤ H x :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun w hw => lt_of_le_of_lt hy hw))
    exact hp.trans_le ((hLo y).trans hh)
  exact ⟨hr,regularlyVaryingAtInfinity_of_tendsto_ratio_one hH hR.1 hr hR⟩

private theorem largeJumpCompoundPoissonLawAndRegularTailV1
    (Pi : Measure Real) (alpha : Real) (hAlpha : 0 < alpha)
    (hSupp : Pi (Iic 0) = 0)
    (hInt : (∫⁻ x : Real in Ioi 0, ENNReal.ofReal (min 1 x) ∂Pi) < ⊤)
    (hReg : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (Pi (Ioi x)).toReal) (-alpha)) :
    ∃ P : ProbabilityMeasure Real, (P : Measure Real) (Iio 0) = 0 ∧
      Tendsto (fun x : Real => ((P : Measure Real) (Ioi x)).toReal /
        (Pi (Ioi x)).toReal) atTop (nhds (1:Real)) ∧
      ∀ θ : Real, 0 ≤ θ → (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂ (P : Measure Real)) =
        ENNReal.ofReal (Real.exp (∫ x : Real in Ioi 1, (Real.exp (-θ*x)-1) ∂Pi)) := by
  let nu := Pi.restrict (Ioi (1:Real))
  let a := Pi (Ioi (1:Real))
  have hA : nu univ = a := by simp [nu,a,Measure.restrict_apply]
  have hAB : a ≤ ∫⁻ x : Real in Ioi 0, ENNReal.ofReal (min 1 x) ∂Pi := by
    calc
      a = ∫⁻ _ : Real in Ioi 1, (1:ENNReal) ∂Pi := by simp [a]
      _ = ∫⁻ x : Real in Ioi 1, ENNReal.ofReal (min 1 x) ∂Pi := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have h : (1:Real) ≤ x := (show (1:Real) < x from hx).le
        simp [min_eq_left h]
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono (Ioi_subset_Ioi (by norm_num)) le_rfl) le_rfl
  have hAF : a < ⊤ := hAB.trans_lt hInt
  have hAL : 0 < a.toReal := hReg.1 1 zero_lt_one
  have hAP : 0 < a := (ENNReal.toReal_pos_iff.mp hAL).1
  letI : IsFiniteMeasure nu := ⟨hA ▸ hAF⟩
  have hNZ : nu (Iio 0) = 0 := by
    rw [show nu = _ from rfl,Measure.restrict_apply measurableSet_Iio]
    have he : Iio (0:Real) ∩ Ioi 1 = ∅ := by
      ext x
      simp only [mem_inter_iff,mem_Iio,mem_Ioi,mem_empty_iff_false,iff_false]
      intro h
      linarith
    rw [he,measure_empty]
  obtain ⟨M,hMP,hMS,hSeries,hExp⟩ := finiteNonnegativeIntensityCompoundPoissonTailAndTransformV1 nu hNZ
  let lam := a.toReal
  let G := largeJumpNormalisedLaw Pi
  letI : IsProbabilityMeasure G := ⟨largeJumpNormalisedLawMassOne Pi hAF hAP⟩
  have hG : G = a⁻¹ • nu := by
    unfold G largeJumpNormalisedLaw
    rw [withDensity_const]
  have hN (x : Real) (hx : 1 ≤ x) : nu (Ioi x) = Pi (Ioi x) := by
    rw [show nu = _ from rfl,Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hx)]
  have hNorm (x : Real) (hx : 1 ≤ x) : lam * (G (Ioi x)).toReal = (Pi (Ioi x)).toReal := by
    rw [hG,Measure.smul_apply,smul_eq_mul,hN x hx,ENNReal.toReal_mul,ENNReal.toReal_inv]
    change lam * (lam⁻¹ * (Pi (Ioi x)).toReal) = _
    rw [← mul_assoc,mul_inv_cancel₀ (ne_of_gt hAL),one_mul]
  have hGP (x : Real) (hx : 0 < x) : 0 < G (Ioi x) := by
    let y := max 1 x
    have hr := hReg.1 y (zero_lt_one.trans_le (le_max_left _ _))
    change 0 < (Pi (Ioi y)).toReal at hr
    have hn := hNorm y (le_max_left _ _)
    have hGy : 0 < (G (Ioi y)).toReal := by
      by_contra! h
      rw [← hn] at hr
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hAL.le h)) hr
    exact ((ENNReal.toReal_pos_iff.mp hGy).1).trans_le
      (measure_mono (Ioi_subset_Ioi (le_max_right _ _)))
  have hConv := regularVariationConvolutionAllOrdersRatioTendstoOne Pi alpha hAlpha hSupp hAF hAP hReg
  obtain ⟨C,hC,hBound⟩ := kestenBoundSubexponentialConvolution G hGP hConv 1 zero_lt_one
  have hMSeries (x : Real) (hx : 0 < x) : (M (Ioi x)).toReal =
      Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
        ((convolutionPower G (n+1)) (Ioi x)).toReal := by
    have hs := hSeries (show 0 < (nu univ).toReal by rw [hA]; exact hAL) x hx
    rw [hA,← hG] at hs
    exact hs
  have hTail := compoundPoissonTailRatioFromConvolutionEnvelopeV1 G M lam C (1+1) hAL hC.le
    (by norm_num) hGP hConv hBound hMSeries
  refine ⟨⟨M,hMP⟩,hMS,?_,?_⟩
  · apply hTail.congr'
    filter_upwards [eventually_ge_atTop (1:Real)] with x hx
    change (M (Ioi x)).toReal / (lam * (G (Ioi x)).toReal) = (M (Ioi x)).toReal / (Pi (Ioi x)).toReal
    rw [hNorm x hx]
  · intro θ hθ
    let f (x : Real) := Real.exp (-θ*x)
    have hf : Measurable f := (measurable_const.mul measurable_id).exp
    have ha : ∀ᵐ x ∂nu, f x ≤ 1 := by
      apply (ae_restrict_iff' measurableSet_Ioi).2
      refine Eventually.of_forall (fun x hx => Real.exp_le_one_iff.mpr ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (zero_le_one.trans (show 1 < x from hx).le)
    have hi : Integrable f nu := by
      apply Integrable.of_bound (C := 1) hf.aestronglyMeasurable
      filter_upwards [ha] with x hx
      rwa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hz : (∫⁻ x, ENNReal.ofReal (f x) ∂nu) ≠ ⊤ := by
      have hh := hi.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_enorm] at hh
      exact (lt_top_iff_ne_top.mp (by simpa only [f,Real.enorm_eq_ofReal (Real.exp_nonneg _)] using hh))
    have hh := hExp (-θ) hz
    change (∫⁻ x, ENNReal.ofReal (f x) ∂M) = _ at hh
    change (∫⁻ x, ENNReal.ofReal (f x) ∂M) = _
    rw [hh]
    congr 2
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => Real.exp_nonneg _)) hf.aestronglyMeasurable]
    change (∫ x, f x ∂nu) - (nu univ).toReal = ∫ x, (f x - 1) ∂nu
    rw [integral_sub hi (integrable_const 1)]
    simp [Measure.real]

open MeasureTheory Set Filter Kyprianou.Ch07 Kyprianou.Ch05
open scoped ENNReal Topology

 theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (H : Omega → Real)
    (d alpha : Real) (PiH : Measure Real)
    (hHMeasurable : Measurable H)
    (hHNonnegative : ∀ᵐ omega ∂P, 0 ≤ H omega)
    (hD : 0 ≤ d)
    (hAlpha : 0 < alpha)
    (hPiPositiveSupport : PiH (Set.Iic (0 : Real)) = 0)
    (hPiLevy : (∫⁻ x : Real in Set.Ioi 0,
      ENNReal.ofReal (min 1 x) ∂PiH) < ⊤)
    (hLaplace : ∀ theta : Real, 0 ≤ theta →
       (∫ omega, Real.exp (-theta * H omega) ∂P) =
        Real.exp (-(d * theta +
          ∫ x : Real in Set.Ioi (0 : Real),
            (1 - Real.exp (-theta * x)) ∂PiH)))
    (hRegularPi : Kyprianou.Ch05.RegularlyVaryingAtInfinity
       (fun x : Real => (PiH (Set.Ioi x)).toReal) (-alpha)) :
    (Tendsto (fun x : Real =>
       (P {omega | x < H omega}).toReal /
         (PiH (Set.Ioi x)).toReal) atTop (nhds (1 : Real))) ∧
    Kyprianou.Ch05.RegularlyVaryingAtInfinity
       (fun x : Real => (P {omega | x < H omega}).toReal) (-alpha) := by
  classical
  let nuS := PiH.restrict (Ioc (0:Real) 1)
  let nuL := PiH.restrict (Ioi (1:Real))
  let R (x : Real) := (PiH (Ioi x)).toReal
  have hSa : ∀ᵐ x ∂ nuS, x ∈ Ioc (0:Real) 1 := ae_restrict_mem measurableSet_Ioc
  have hIa : Integrable (fun x : Real => x) nuS := by
    refine ⟨measurable_id.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have he :
        (∫⁻ x : Real, ‖x‖ₑ ∂nuS) =
          ∫⁻ x : Real, ENNReal.ofReal (min 1 x) ∂nuS := by
      apply lintegral_congr_ae
      filter_upwards [hSa] with x hx
      rw [min_eq_right hx.2,Real.enorm_eq_ofReal hx.1.le]
    rw [he]
    exact (lintegral_mono' (Measure.restrict_mono (show Ioc (0:Real) 1 ⊆ Ioi 0 from fun _ hx => hx.1) le_rfl) le_rfl).trans_lt hPiLevy
  obtain ⟨A,hAS,hAT,hAL⟩ := largeJumpCompoundPoissonLawAndRegularTailV1 PiH alpha hAlpha
    hPiPositiveSupport hPiLevy hRegularPi
  obtain ⟨B,hBS,hBM,hBL⟩ := boundedPositiveJumpIntensityLaplaceLawV1 nuS hSa hIa
  let MA := (A : Measure Real)
  let MB := (B : Measure Real)
  let Q := MA.prod MB
  let X (w : Real × Real) := w.1
  let Y (w : Real × Real) := d+w.2
  let Z (w : Real × Real) := X w + Y w
  have hZm : Measurable Z := measurable_fst.add (measurable_const.add measurable_snd)
  have hBnn : ∀ᵐ x ∂MB, 0 ≤ x := by
    apply ae_iff.mpr
    simp only [not_le]
    change MB (Iio (0:Real)) = 0
    exact hBS
  have hYnn : ∀ᵐ w ∂Q, 0 ≤ Y w := by
    have he : Measure.map Prod.snd Q = MB := by simp [Q,Measure.map_snd_prod]
    have hY' : ∀ᵐ x ∂MB, 0 ≤ d+x := hBnn.mono (fun _ hx => add_nonneg hD hx)
    have hm : MeasurableSet {x : Real | 0 ≤ d+x} :=
      measurableSet_le measurable_const (measurable_const.add measurable_id)
    apply (ae_map_iff measurable_snd.aemeasurable hm).1
    rwa [he]
  have hQA (x : Real) : Q {w | x < X w} = MA (Ioi x) := by
    have he : Measure.map Prod.fst Q = MA := by simp [Q,Measure.map_fst_prod]
    rw [← he,Measure.map_apply measurable_fst measurableSet_Ioi]
    rfl
  have hQB (x : Real) : Q {w | x < Y w} = MB (Ioi (x-d)) := by
    have he : Measure.map Prod.snd Q = MB := by simp [Q,Measure.map_snd_prod]
    rw [← he,Measure.map_apply measurable_snd measurableSet_Ioi]
    congr 1
    ext w
    change x < d+w.2 ↔ x-d < w.2
    constructor <;> intro hh <;> linarith
  have hLight (x : Real) (hx : 0 < x) :
      (Q {w | x < Y w}).toReal ≤ (Real.exp d * (∫⁻ y, ENNReal.ofReal (Real.exp y) ∂MB).toReal) * Real.exp (-1*x) := by
    rw [hQB]
    have he : ENNReal.ofReal (Real.exp (x-d)) * MB (Ioi (x-d)) ≤
        ∫⁻ y, ENNReal.ofReal (Real.exp y) ∂MB := by
      calc
        _ = ∫⁻ _ : Real in Ioi (x-d), ENNReal.ofReal (Real.exp (x-d)) ∂MB := by simp [mul_comm]
        _ ≤ ∫⁻ y : Real in Ioi (x-d), ENNReal.ofReal (Real.exp y) ∂MB := by
          apply setLIntegral_mono' measurableSet_Ioi
          intro y hy
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hy.le)
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hh := ENNReal.toReal_mono hBM.ne he
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hh
    calc
      _ ≤ (∫⁻ y, ENNReal.ofReal (Real.exp y) ∂MB).toReal / Real.exp (x-d) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hh)
      _ = _ := by rw [div_eq_mul_inv,← Real.exp_neg,neg_sub,sub_eq_add_neg,Real.exp_add]; ring
  have hRMon (x y : Real) (_ : 0 < x) (hxy : x ≤ y) : R y ≤ R x := by
    apply ENNReal.toReal_mono
    · exact (ENNReal.toReal_pos_iff.mp (hRegularPi.1 x ‹0 < x›)).2.ne
    · exact measure_mono (Ioi_subset_Ioi hxy)
  have hA' : Tendsto (fun x : Real => (Q {w | x < X w}).toReal / R x) atTop (nhds (1:Real)) := by
    simpa only [hQA] using hAT
  have hhTail := nonnegativeSumTailRegularVariationWithLightRemainderV1 Q X Y R (-alpha)
    (Real.exp d * (∫⁻ y, ENNReal.ofReal (Real.exp y) ∂MB).toReal) 1
    (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg) zero_lt_one
    hYnn hRegularPi hRMon hA' hLight
  have hPiSplit : PiH.restrict (Ioi (0:Real)) = nuS+nuL := by
    have he : Ioc (0:Real) 1 ∪ Ioi 1 = Ioi 0 := by
      ext x
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (h|h)
        · exact h.1
        · linarith
      · intro h
        by_cases hx : x ≤ 1
        · exact Or.inl ⟨h,hx⟩
        · exact Or.inr (lt_of_not_ge hx)
    have hDis : Disjoint (Ioc (0:Real) 1) (Ioi 1) := by
      apply Set.disjoint_left.mpr
      intro x hs hl
      exact not_lt_of_ge hs.2 hl
    rw [← he,Measure.restrict_union hDis measurableSet_Ioi]
  have hLfin : IsFiniteMeasure nuL := by
    constructor
    rw [show nuL = _ from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    calc
      PiH (Ioi 1) = ∫⁻ _ : Real in Ioi 1, (1:ENNReal) ∂PiH := by simp
      _ ≤ ∫⁻ x : Real in Ioi 1, ENNReal.ofReal (min 1 x) ∂PiH := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro x hx
        simp [min_eq_left (show (1:Real) < x from hx).le]
      _ < ⊤ := (lintegral_mono' (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl) le_rfl).trans_lt hPiLevy
  letI := hLfin
  have hDiff (θ : Real) (hθ : 0 < θ) :
      (∫ x : Real in Ioi 1, (Real.exp (-θ*x)-1) ∂PiH)
        + (∫ x : Real in Ioc 0 1, (Real.exp (-θ*x)-1) ∂PiH) =
      -(∫ x : Real in Ioi 0, (1 - Real.exp (-θ*x)) ∂PiH) := by
    let f (x : Real) := Real.exp (-θ*x)-1
    have hf : Measurable f := (measurable_const.mul measurable_id).exp.sub measurable_const
    have hSI : Integrable f nuS := by
      apply (hIa.const_mul θ).mono' hf.aestronglyMeasurable
      filter_upwards [hSa] with x hx
      obtain ⟨_,_,ha,hb⟩ := boundedSmallJumpExponentialIncrementsV1 θ x hθ.le hx.1.le hx.2
      rw [Real.norm_eq_abs,abs_of_nonpos (show f x ≤ 0 by dsimp [f]; linarith)]
      dsimp [f]; linarith
    have hLI : Integrable f nuL := by
      apply Integrable.of_bound (C := 1) hf.aestronglyMeasurable
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      refine Eventually.of_forall (fun x hx => ?_)
      have hxp : 0 ≤ x := zero_le_one.trans (show 1 < x from hx).le
      have hle : Real.exp (-θ*x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hxp)
      rw [Real.norm_eq_abs,abs_of_nonpos (show f x ≤ 0 by dsimp [f]; linarith)]
      dsimp [f]; linarith [Real.exp_nonneg (-θ*x)]
    have he : f = fun x : Real => -(1 - Real.exp (-θ*x)) := by funext x; dsimp [f]; ring
    change (∫ x, f x ∂nuL) + (∫ x, f x ∂nuS) = _
    rw [add_comm,← integral_add_measure hSI hLI,← hPiSplit,he,integral_neg]
  have hLapH (θ : Real) (hθ : 0 < θ) :
      (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂ (P.map H)) =
      ENNReal.ofReal (Real.exp (-(d*θ+∫ x : Real in Ioi 0, (1-Real.exp (-θ*x)) ∂PiH))) := by
    let v (w : Omega) := Real.exp (-θ*H w)
    have hm : Measurable v := (measurable_const.mul hHMeasurable).exp
    have hi : Integrable v P := by
      apply Integrable.of_bound (C := 1) hm.aestronglyMeasurable
      filter_upwards [hHNonnegative] with x hx
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hx
    have hme : Measurable (fun x : Real => ENNReal.ofReal (Real.exp (-θ*x))) :=
      (measurable_const.mul measurable_id).exp.ennreal_ofReal
    rw [lintegral_map hme hHMeasurable]
    change (∫⁻ w, ENNReal.ofReal (v w) ∂P) = _
    have hfin : (∫⁻ w, ENNReal.ofReal (v w) ∂P) ≠ ⊤ := by
      have h := hi.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_enorm] at h
      exact (lt_top_iff_ne_top.mp (by simpa only [v,Real.enorm_eq_ofReal (Real.exp_nonneg _)] using h))
    rw [← ENNReal.ofReal_toReal hfin,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => Real.exp_nonneg _)) hm.aestronglyMeasurable]
    exact congrArg ENNReal.ofReal (hLaplace θ hθ.le)
  have hLapQ (θ : Real) (hθ : 0 < θ) :
      (∫⁻ x : Real, ENNReal.ofReal (Real.exp (-θ*x)) ∂ (Q.map Z)) =
      ENNReal.ofReal (Real.exp (-(d*θ+∫ x : Real in Ioi 0, (1-Real.exp (-θ*x)) ∂PiH))) := by
    let f (x : Real) := ENNReal.ofReal (Real.exp (-θ*x))
    have hf : Measurable f := (measurable_const.mul measurable_id).exp.ennreal_ofReal
    have hfm (x y : Real) : f (x+y) = f x * f y := by
      dsimp [f]
      rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [lintegral_map hf hZm]
    have hfz : Measurable (fun w : Real × Real => f (Z w)) := hf.comp hZm
    rw [lintegral_prod _ hfz.aemeasurable]
    change (∫⁻ x : Real, ∫⁻ y : Real, f (x+(d+y)) ∂MB ∂MA) = _
    have hInner (x : Real) : (∫⁻ y : Real, f (x+(d+y)) ∂MB) =
        f x * (f d * ∫⁻ y : Real, f y ∂MB) := by
      have hh (y : Real) : f (x+(d+y)) = f x * (f d * f y) := by
        rw [hfm x (d+y),hfm d y]
      simp_rw [hh,← mul_assoc]
      exact lintegral_const_mul (f x * f d) hf
    simp_rw [hInner]
    rw [lintegral_mul_const _ hf]
    change (∫⁻ x, f x ∂MA) * (f d * ∫⁻ y, f y ∂MB) = _
    rw [hAL θ hθ.le,hBL θ hθ.le]
    dsimp [f]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add,← Real.exp_add]
    congr 2
    linarith [hDiff θ hθ]
  have hEq : P.map H = Q.map Z := by
    apply measureEqOfFinitePositiveLaplace
    · intro θ hθ
      rw [hLapH θ hθ]
      exact ENNReal.ofReal_lt_top
    · intro θ hθ
      rw [hLapH θ hθ,hLapQ θ hθ]
  have hTailEq (x : Real) : P {w | x < H w} = Q {w | x < X w + Y w} := by
    have he := congrArg (fun μ : Measure Real => μ (Ioi x)) hEq
    rw [Measure.map_apply hHMeasurable measurableSet_Ioi,Measure.map_apply hZm measurableSet_Ioi] at he
    exact he
  simpa only [hTailEq] using hhTail
