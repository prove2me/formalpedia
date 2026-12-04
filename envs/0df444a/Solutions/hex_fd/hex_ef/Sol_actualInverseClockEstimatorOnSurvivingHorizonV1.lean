-- Prove2me | solution 1 for actualInverseClockEstimatorOnSurvivingHorizonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:54:51.450526+00:00
-- url     : https://prove2.me/submissions/9e840ee5-8ec2-4f2c-aef4-2b5c51aa89af

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Neighborhoods
import Theorems.hex_f1.hex_f7.Thm_Kyprianou_Ch06_WorkerC_conditionedKilledIncrementRegeneration
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped Topology NNReal Interval ENNReal BigOperators
set_option autoImplicit false

private theorem survivingRegenerativeMeshPairwiseIndependentV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
    (R : NNReal → Set Ω)
    (hG : Monotone G) (hGm : ∀ t, G t ≤ m)
    (hZ : ∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t))
    (hR : ∀ t, @MeasurableSet Ω (G t) (R t))
    (hAnti : Antitone R) (hPos : ∀ t, P (R t) ≠ 0)
    (hReg : ∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B))
    (H : NNReal) (k : ℕ) (a b : Fin k → NNReal)
    (hab : ∀ i, a i ≤ b i) (hH : ∀ i, b i ≤ H)
    (hSep : ∀ i j, i < j → b i ≤ a j) :
    let Q := (P (R H))⁻¹ • P.restrict (R H)
    let J (i : Fin k) (w : Ω) := Z (b i) w - Z (a i) w
    IsProbabilityMeasure Q ∧ Pairwise (fun i j => IndepFun (J i) (J j) Q) ∧
      ∀ i, Q.map (J i) = ((P (R (b i-a i)))⁻¹ • P.restrict (R (b i-a i))).map (Z (b i-a i)) := by
  dsimp only
  let Q := (P (R H))⁻¹ • P.restrict (R H)
  let J (i : Fin k) (w : Ω) := Z (b i) w - Z (a i) w
  have hZG (u v : NNReal) (h : u ≤ v) :
      @Measurable Ω _ (G v) inferInstance (Z u) := (hZ u).mono (hG h) le_rfl
  have hZ0 (u : NNReal) : Measurable (Z u) := (hZ u).mono (hGm u) le_rfl
  have hJ (i : Fin k) : @Measurable Ω _ (G (b i)) inferInstance (J i) :=
    (((hZ (b i)).fst).sub (hZG (a i) (b i) (hab i)).fst).prodMk
      (((hZ (b i)).snd).sub (hZG (a i) (b i) (hab i)).snd)
  have hJ0 (i : Fin k) : Measurable (J i) := (hJ i).mono (hGm _) le_rfl
  obtain ⟨hQ,hCond⟩ := Kyprianou.Ch06.WorkerC.conditionedKilledIncrementRegeneration
    P G Z R hG hGm hZ hR hAnti hPos hReg H
  letI : IsProbabilityMeasure Q := hQ
  have hC (i : Fin k) (D : Set Ω) (hD : @MeasurableSet Ω (G (a i)) D)
      (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      Q (D ∩ J i ⁻¹' B) =
        Q D * ((P (R (b i-a i)))⁻¹ * P (R (b i-a i) ∩ Z (b i-a i) ⁻¹' B)) := by
    have hle : a i + (b i-a i) ≤ H := by rw [add_tsub_cancel_of_le (hab i)]; exact hH i
    change Q (D ∩ {w | Z (b i) w - Z (a i) w ∈ B}) = _
    simpa only [Q,add_tsub_cancel_of_le (hab i)] using
      (hCond (a i) (b i-a i) hle D hD B hB)
  have hM (i : Fin k) (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      Q (J i ⁻¹' B) = (P (R (b i-a i)))⁻¹ * P (R (b i-a i) ∩ Z (b i-a i) ⁻¹' B) := by
    simpa using hC i univ (@MeasurableSet.univ Ω (G (a i))) B hB
  refine ⟨hQ,?_,?_⟩
  · have hSepInd (i j : Fin k) (hij : i < j) : IndepFun (J i) (J j) Q := by
      apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
      intro A B hA hB
      have hAi : @MeasurableSet Ω (G (a j)) (J i ⁻¹' A) :=
        hG (hSep i j hij) _ ((hJ i) hA)
      rw [hC j _ hAi B hB,← hM j B hB]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hSepInd i j h
    · exact (hSepInd j i h).symm
  · intro i
    ext B hB
    rw [Measure.map_apply (hJ0 i) hB, Measure.map_apply (hZ0 _) hB,
        hM i B hB, Measure.smul_apply,smul_eq_mul,Measure.restrict_apply ((hZ0 _) hB),inter_comm]

private theorem conditionedSurvivalLaplaceSubtractsKillingRateV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (R : NNReal → Set Ω) (hR : ∀ t, MeasurableSet (R t))
    (φ : ℝ → ℝ)
    (hφ : ∀ q : ℝ, 0 ≤ q → ∀ t : NNReal,
      (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q)) :
    (∀ q : ℝ, 0 ≤ q → φ 0 ≤ φ q) ∧
    ∀ (q : ℝ), 0 ≤ q → ∀ t : NNReal,
      (∫ w, Real.exp (-q * ((Z t w).1:ℝ)) ∂((P (R t))⁻¹ • P.restrict (R t))) =
        Real.exp (-(t:ℝ) * (φ q-φ 0)) := by
  have hMu (t : NNReal) : (P (R t)).toReal = Real.exp (-(t:ℝ) * φ 0) := by
    have he := hφ 0 le_rfl t
    simpa [Measure.real,Measure.restrict_apply (hR t)] using he
  refine ⟨?_,?_⟩
  · intro q hq
    let f (w : Ω) := Real.exp (-q * ((Z 1 w).1:ℝ))
    have hb : ∀ w, f w ≤ 1 := fun w =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (Z 1 w).1.2)
    have hint : (∫ w in R 1, f w ∂P) ≤ ∫ _ : Ω in R 1, (1 : ℝ) ∂P :=
      integral_mono_of_nonneg (.of_forall (fun _ => (Real.exp_pos _).le))
        (integrable_const _) (.of_forall hb)
    have hh := hφ q hq 1
    rw [show (∫ w in R 1, f w ∂P) = Real.exp (-(↑(1:NNReal):ℝ) * φ q) from hh] at hint
    have hz := hφ 0 le_rfl 1
    simp only [neg_zero,zero_mul,Real.exp_zero] at hz
    rw [hz,Real.exp_le_exp] at hint
    simp at hint
    exact hint
  · intro q hq t
    rw [integral_smul_measure,ENNReal.toReal_inv,hMu,hφ q hq]
    rw [smul_eq_mul,← Real.exp_neg,← Real.exp_add]
    congr 1
    ring

private theorem dyadicSamplesFillClosedRightContinuousRangeV1
    (p : ℝ → ℝ) (s : ℝ) (hs : 0 < s)
    (hP : ∀ r ∈ Icc (0:ℝ) s, ContinuousWithinAt p (Ici r) r) :
    let R (n : ℕ) := (fun i : ℕ => p (s*(i:ℝ)/(2:ℝ)^n)) '' Iic ((2:ℕ)^n)
    Monotone R ∧ closure (⋃ n, R n) = closure (p '' Icc 0 s) := by
  dsimp only
  let R (n : ℕ) := (fun i : ℕ => p (s*(i:ℝ)/(2:ℝ)^n)) '' Iic ((2:ℕ)^n)
  change Monotone R ∧ closure (⋃ n, R n) = closure (p '' Icc 0 s)
  refine ⟨monotone_nat_of_le_succ ?_,?_⟩
  · intro n y hy
    obtain ⟨i,hi,rfl⟩ := hy
    refine ⟨i*2,?_,?_⟩
    · rw [pow_succ]
      exact Nat.mul_le_mul_right _ hi
    · congr 1
      push_cast
      rw [pow_succ]
      field_simp
  · apply Subset.antisymm
    · apply closure_mono
      intro y hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      obtain ⟨i,hi,rfl⟩ := hn
      have hii : (i:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (show i ≤ (2:ℕ)^n from hi)
      have hp : 0 < (2:ℝ)^n := by positivity
      refine ⟨_,⟨by positivity,?_⟩,rfl⟩
      apply (div_le_iff₀ hp).mpr
      exact mul_le_mul_of_nonneg_left hii hs.le
    · apply closure_minimal _ isClosed_closure
      rintro y ⟨r,hr,rfl⟩
      by_cases hre : r = s
      · subst r
        apply subset_closure
        apply mem_iUnion.mpr
        exact ⟨0,1,by simp,by simp⟩
      · have hrs : r < s := lt_of_le_of_ne hr.2 hre
        apply mem_closure_iff_nhds.mpr
        intro O hO
        have hpull : p ⁻¹' O ∈ 𝓝[Ici r] r := (hP r hr).tendsto hO
        obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hpull
        have hAt : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        obtain ⟨N,hN⟩ : ∃ n : ℕ, s/ε < (2:ℝ)^n :=
          ((tendsto_atTop.mp hAt (s/ε+1)).mono (fun n hn => lt_of_lt_of_le (by linarith) hn)).exists
        let d : ℝ := (2:ℝ)^N
        have hd : 0 < d := by dsimp [d]; positivity
        let j : ℕ := ⌊(r*d/s)⌋₊ + 1
        have hf : 0 ≤ r*d/s := div_nonneg (mul_nonneg hr.1 hd.le) hs.le
        have hj : j ≤ (2:ℕ)^N := by
          change ⌊(r*d/s)⌋₊ + 1 ≤ (2:ℕ)^N
          apply Nat.succ_le_of_lt
          apply (Nat.floor_lt hf).mpr
          have he : ((2^N : ℕ):ℝ) = d := by simp [d]
          rw [he,div_lt_iff₀ hs]
          nlinarith
        have hjlo : r < s*(j:ℝ)/d := by
          have hjj := Nat.lt_floor_add_one (r*d/s)
          apply (lt_div_iff₀ hd).mpr
          dsimp [j]
          push_cast
          have he := (div_lt_iff₀ hs).mp hjj
          linarith [mul_comm s ((↑⌊r*d/s⌋₊:ℝ)+1)]
        have hjhi : s*(j:ℝ)/d < r+ε := by
          have hF := Nat.floor_le hf
          have hsd : s < ε*d := by
            have h' := (div_lt_iff₀ hε).mp hN
            simpa [d,mul_comm] using h'
          apply (div_lt_iff₀ hd).mpr
          have hS := mul_le_mul_of_nonneg_right hF hs.le
          rw [div_mul_cancel₀ _ hs.ne'] at hS
          dsimp only [j]
          push_cast
          nlinarith
        let z := s*(j:ℝ)/d
        have hz : z ∈ Metric.ball r ε ∩ Ici r := by
          refine ⟨?_,hjlo.le⟩
          change dist z r < ε
          rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hjlo)]
          linarith
        refine ⟨p z,hsub hz,?_⟩
        exact mem_iUnion.mpr ⟨N,j,hj,rfl⟩

private theorem finiteChronologicalRangeEstimatorMeshIdentityV1
    (p : ℕ → ℝ) (hp : Monotone p) (n : ℕ) (q : ℝ) :
    let g (x : ℝ) := sSup ((p '' Iic n) ∩ Iio x)
    (∫ x in p 0..p n, q * Real.exp (-q * (x - g x))) =
      ∑ i ∈ Finset.range n, (1 - Real.exp (-q * (p (i+1) - p i))) := by
  dsimp only
  let g (x : ℝ) := sSup ((p '' Iic n) ∩ Iio x)
  let f (x : ℝ) := q * Real.exp (-q * (x - g x))
  change (∫ x in p 0..p n, f x) = _
  have hcell (i : ℕ) (hi : i < n) :
      EqOn f (fun x => q * Real.exp (-q * (x - p i))) (Ι (p i) (p (i+1))) := by
    intro x hx
    rw [uIoc_of_le (hp (Nat.le_succ i))] at hx
    have hg : g x = p i := by
      apply le_antisymm
      · apply csSup_le
        · exact ⟨p i,⟨i,hi.le,rfl⟩,hx.1⟩
        · intro z hz
          obtain ⟨⟨j,_,rfl⟩,hj⟩ := hz
          have hji : j ≤ i := by
            by_contra! hc
            exact (not_lt_of_ge (hx.2.trans (hp hc))) hj
          exact hp hji
      · apply le_csSup ⟨x,fun _ h => h.2.le⟩
        exact ⟨⟨i,hi.le,rfl⟩,hx.1⟩
    simp [f,hg]
  have hInt (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (p i) (p (i+1)) := by
    have hC : Continuous (fun x => q * Real.exp (-q * (x - p i))) := by fun_prop
    exact (hC.intervalIntegrable _ _).congr (hcell i hi).symm
  rw [← intervalIntegral.sum_integral_adjacent_intervals hInt]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall (hcell i (Finset.mem_range.mp hi)))]
  have hD (x : ℝ) : HasDerivAt (fun u => -Real.exp (-q * (u - p i)))
      (q * Real.exp (-q * (x-p i))) x := by
    have hh : HasDerivAt (fun u : ℝ => -q * (u - p i)) (-q) x := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id x).sub_const (p i)).const_mul (-q))
    convert hh.exp.neg using 1 <;> try rfl
    ring
  calc
    _ = -(Real.exp (-q * (p (i+1)-p i))) - (-(Real.exp (-q * (p i-p i)))) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p i) (b := p (i+1))
        (f := fun u : ℝ => -Real.exp (-q * (u-p i)))
        (fun x _ => hD x)
        ((show Continuous (fun x => q * Real.exp (-q * (x-p i))) from by fun_prop).intervalIntegrable _ _)
    _ = _ := by simp [sub_eq_add_neg,add_comm]

private theorem strictPrefixSupOfIncreasingDenseRangeApproximationV1
    (R : ℕ → Set ℝ) (hR : Monotone R) (h0 : ∀ n, 0 ∈ R n)
    (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => sSup (R n ∩ Iio x)) atTop
      (𝓝 (sSup (closure (⋃ n, R n) ∩ Iio x))) := by
  let S := closure (⋃ n, R n)
  let g (n : ℕ) := sSup (R n ∩ Iio x)
  let G := sSup (S ∩ Iio x)
  have hSbd : BddAbove (S ∩ Iio x) := ⟨x,fun _ hz => hz.2.le⟩
  have hRbd (n : ℕ) : BddAbove (R n ∩ Iio x) := ⟨x,fun _ hz => hz.2.le⟩
  have hRne (n : ℕ) : (R n ∩ Iio x).Nonempty := ⟨0,h0 n,hx⟩
  have hSne : (S ∩ Iio x).Nonempty := ⟨0,subset_closure (mem_iUnion.mpr ⟨0,h0 0⟩),hx⟩
  have hSub (n : ℕ) : R n ∩ Iio x ⊆ S ∩ Iio x := fun y hy =>
    ⟨subset_closure (mem_iUnion.mpr ⟨n,hy.1⟩),hy.2⟩
  have hg (n m : ℕ) (hnm : n ≤ m) : g n ≤ g m :=
    csSup_le_csSup (hRbd m) (hRne n) (fun _ hy => ⟨hR hnm hy.1,hy.2⟩)
  have hgG (n : ℕ) : g n ≤ G := csSup_le_csSup hSbd (hRne n) (hSub n)
  change Tendsto g atTop (𝓝 G)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨y,hy,hay⟩ := exists_lt_of_lt_csSup hSne ha
    have hyO : y ∈ Ioo a x := ⟨hay,hy.2⟩
    have hyN : Ioo a x ∈ 𝓝 y := isOpen_Ioo.mem_nhds hyO
    have hyC : y ∈ closure (⋃ n, R n) := hy.1
    obtain ⟨z,hzO,hzR⟩ := mem_closure_iff_nhds.mp hyC (Ioo a x) hyN
    obtain ⟨n,hn⟩ := mem_iUnion.mp hzR
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hzO.1.trans_le ((le_csSup (hRbd n) ⟨hn,hzO.2⟩).trans (hg n m hm))
  · intro a ha
    exact Eventually.of_forall (fun n => (hgG n).trans_lt ha)

private theorem strictPrefixSupMonotonePositiveRange
    (R : Set ℝ) (h0 : 0 ∈ R) (hR : R ⊆ Ici 0) :
    Monotone (fun x : ℝ => sSup (R ∩ Iio x)) := by
  intro x y hxy
  change sSup (R ∩ Iio x) ≤ sSup (R ∩ Iio y)
  have hSame (z : ℝ) (hz : z ≤ 0) : R ∩ Iio z = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (not_lt_of_ge (hz.trans (hR hv.1))) hv.2
  have hBdd (z : ℝ) : BddAbove (R ∩ Iio z) := ⟨z,fun _ hv => hv.2.le⟩
  by_cases hx : 0 < x
  · exact csSup_le_csSup (hBdd y) ⟨0,h0,hx⟩ (fun _ hz => ⟨hz.1,hz.2.trans_le hxy⟩)
  · rw [hSame x (le_of_not_gt hx),Real.sSup_empty]
    by_cases hy : 0 < y
    · exact le_csSup (hBdd y) ⟨h0,hy⟩
    · rw [hSame y (le_of_not_gt hy),Real.sSup_empty]

private theorem chronologicalRangeEstimatorLimitFromIncreasingRangesV1
    (R : ℕ → Set ℝ) (hR : Monotone R) (h0 : ∀ n, 0 ∈ R n)
    (hPos : ∀ n, R n ⊆ Ici 0) (b q : ℝ) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    Tendsto (fun n => ∫ x in 0..b,
      q * Real.exp (-q * (x - sSup (R n ∩ Iio x)))) atTop
      (𝓝 (∫ x in 0..b, q * Real.exp (-q * (x - sSup (closure (⋃ n, R n) ∩ Iio x))))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => q)
  · exact Eventually.of_forall (fun n => by
      have hm := (strictPrefixSupMonotonePositiveRange (R n) (h0 n) (hPos n)).measurable
      exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.sub hm)))).aestronglyMeasurable))
  · exact Eventually.of_forall (fun n => Eventually.of_forall (fun x hx => by
      rw [uIoc_of_le hb] at hx
      have hm : sSup (R n ∩ Iio x) ≤ x :=
        csSup_le ⟨0,h0 n,hx.1⟩ (fun _ h => h.2.le)
      have hq' : -q * (x-sSup (R n ∩ Iio x)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (sub_nonneg.mpr hm)
      rw [Real.norm_of_nonneg (mul_nonneg hq (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right hq (Real.exp_le_one_iff.mpr hq')))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun x hx => by
      rw [uIoc_of_le hb] at hx
      have hc : Continuous (fun z : ℝ => q * Real.exp (-q * (x-z))) := by fun_prop
      exact hc.continuousAt.tendsto.comp (strictPrefixSupOfIncreasingDenseRangeApproximationV1 R hR h0 x hx.1))

private theorem independentBoundedMeshLimitSquaredErrorV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ → ℕ) (W : ∀ n : ℕ, Fin (k n) → Ω → ℝ)
    (hW : ∀ n i, Measurable (W n i))
    (hB : ∀ n i, ∀ᵐ w ∂P, 0 ≤ W n i w ∧ W n i w ≤ 1)
    (hI : ∀ n, Pairwise (fun i j : Fin (k n) => IndepFun (W n i) (W n j) P))
    (A : Ω → ℝ) (m : ℝ)
    (hA : ∀ᵐ w ∂P, Tendsto (fun n => ∑ i, W n i w) atTop (𝓝 (A w)))
    (hM : Tendsto (fun n => ∑ i, ∫ w, W n i w ∂P) atTop (𝓝 m))
    (hbound : ∀ n, (∑ i, ∫ w, W n i w ∂P) ≤ m) :
    (∫⁻ w, ENNReal.ofReal ((A w - m)^2) ∂P) ≤ ENNReal.ofReal m := by
  let U (n : ℕ) (w : Ω) := ∑ i, W n i w
  let M (n : ℕ) := ∑ i, ∫ w, W n i w ∂P
  have hWL (n : ℕ) (i : Fin (k n)) : MemLp (W n i) 2 P :=
    MemLp.of_bound (hW n i).aestronglyMeasurable 1
      ((hB n i).mono (fun w hw => by simpa [Real.norm_of_nonneg hw.1] using hw.2))
  have hUL (n : ℕ) : MemLp (U n) 2 P := by
    convert memLp_finsetSum Finset.univ (fun i _ => hWL n i) using 1
  have hMEq (n : ℕ) : (∫ w, U n w ∂P) = M n := by
    simpa [U,M] using (integral_finsetSum (μ := P) Finset.univ
      (fun i _ => (hWL n i).integrable (by norm_num)))
  have hVar (n : ℕ) (i : Fin (k n)) : variance (W n i) P ≤ ∫ w, W n i w ∂P := by
    rw [variance_eq_sub (hWL n i)]
    have hi := (hWL n i).integrable (by norm_num)
    have hS : ∫ w, (W n i w)^2 ∂P ≤ ∫ w, W n i w ∂P :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _)) hi
        ((hB n i).mono (fun w hw => by nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]))
    exact (sub_le_self _ (sq_nonneg _)).trans hS
  have hFS (n : ℕ) : variance (U n) P ≤ M n := by
    have hv : variance (∑ i, W n i) P = ∑ i, variance (W n i) P :=
      IndepFun.variance_sum (fun i _ => hWL n i) (fun i _ j _ h => hI n h)
    have hu : (∑ i, W n i) = U n := by ext w; simp [U,Finset.sum_apply]
    rw [← hu,hv]
    exact Finset.sum_le_sum (fun i _ => hVar n i)
  let f (n : ℕ) (w : Ω) := ENNReal.ofReal ((U n w - M n)^2)
  have hf : ∀ n, AEMeasurable (f n) P := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable (((hUL n).aemeasurable.sub_const _).pow_const _)
  have hF (n : ℕ) : (∫⁻ w, f n w ∂P) ≤ ENNReal.ofReal m := by
    have he := ofReal_variance (hUL n)
    rw [evariance_eq_lintegral_ofReal,hMEq] at he
    exact he ▸ (ENNReal.ofReal_le_ofReal ((hFS n).trans (hbound n)))
  have hAE : ∀ᵐ w ∂P, liminf (fun n => f n w) atTop = ENNReal.ofReal ((A w - m)^2) := by
    filter_upwards [hA] with w hw
    have hL : Tendsto (fun n => U n w - M n) atTop (𝓝 (A w - m)) := hw.sub hM
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL.pow 2)).liminf_eq
  calc
    _ = ∫⁻ w, liminf (fun n => f n w) atTop ∂P := lintegral_congr_ae (hAE.mono (fun _ hw => hw.symm))
    _ ≤ liminf (fun n => ∫⁻ w, f n w ∂P) atTop := lintegral_liminf_le' hf
    _ ≤ _ := by
      rw [Filter.liminf_eq_iSup_iInf_of_nat]
      exact iSup_le (fun n => (iInf_le_of_le n (iInf_le_of_le le_rfl le_rfl)).trans (hF n))

private theorem exponentialMeshMeansTendstoTheirRateV1 (c : ℝ) (hc : 0 ≤ c) :
    let m (n : ℕ) := ((n+1:ℕ):ℝ) * (1 - Real.exp (-c / ((n+1:ℕ):ℝ)))
    Tendsto m atTop (𝓝 c) ∧ ∀ n, m n ≤ c := by
  dsimp only
  let m (n : ℕ) := ((n+1:ℕ):ℝ) * (1 - Real.exp (-c / ((n+1:ℕ):ℝ)))
  have hUp (n : ℕ) : m n ≤ c := by
    let N : ℝ := ((n+1:ℕ):ℝ)
    have hN : 0 < N := by dsimp [N]; positivity
    have hExp := Real.add_one_le_exp (-c / N)
    have h : 1 - Real.exp (-c / N) ≤ c / N := by simp only [neg_div] at hExp ⊢; linarith
    calc
      m n = N * (1 - Real.exp (-c / N)) := rfl
      _ ≤ N * (c / N) := mul_le_mul_of_nonneg_left h hN.le
      _ = c := by field_simp
  have hLo (n : ℕ) :
      c / (1 + c / ((n+1:ℕ):ℝ)) ≤ m n := by
    let N : ℝ := ((n+1:ℕ):ℝ)
    have hN : 0 < N := by dsimp [N]; positivity
    let x := c/N
    have hx : 0 ≤ x := div_nonneg hc hN.le
    have hExp : Real.exp (-x) ≤ (1+x)⁻¹ := by
      rw [Real.exp_neg]
      apply (inv_le_inv₀ (Real.exp_pos x) (by linarith : 0 < 1+x)).mpr
      linarith [Real.add_one_le_exp x]
    have hRepl : m n = N * (1 - Real.exp (-x)) := by
      dsimp [m,N,x]
      rw [neg_div]
    calc
      _ = N * (1 - (1+x)⁻¹) := by
        change c / (1+x) = N * (1 - (1+x)⁻¹)
        have hpos : 0 < 1+x := by linarith
        field_simp
        dsimp [x]
        field_simp
        ring
      _ ≤ m n := by
        rw [hRepl]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hExp _) hN.le
  have hDiv : Tendsto (fun n : ℕ => c / ((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul c
    convert hh using 2 <;> simp [div_eq_mul_inv]
  have hLim : Tendsto (fun n : ℕ => c / (1 + c / ((n+1:ℕ):ℝ))) atTop (𝓝 c) := by
    have h := (tendsto_const_nhds (x := c) (f := (atTop : Filter ℕ))).div (tendsto_const_nhds.add hDiv) (by norm_num : (1:ℝ)+0 ≠ 0)
    simpa only [Pi.div_def,add_zero,div_one] using h
  refine ⟨?_, hUp⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLim tendsto_const_nhds hLo hUp

private theorem chronologicalRangeEstimatorDyadicL2V1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ) (hYm : ∀ t, Measurable (Y t))
    (s q C : ℝ) (hs : 0 < s) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hPath : ∀ᵐ w ∂P, Y 0 w = 0 ∧ Monotone (fun t => Y t w) ∧
      ∀ t ∈ Icc (0:ℝ) s, ContinuousWithinAt (fun r => Y r w) (Ici t) t)
    (hExp : ∀ (n : ℕ) (i : Fin ((2:ℕ)^n)),
      (∫ w, Real.exp (-q * (Y (s*((i.val+1:ℕ):ℝ)/(2:ℝ)^n) w -
        Y (s*(i.val:ℝ)/(2:ℝ)^n) w)) ∂P) = Real.exp (-C/(2:ℝ)^n))
    (hIndep : ∀ n, Pairwise (fun i j : Fin ((2:ℕ)^n) =>
      IndepFun (fun w => Y (s*((i.val+1:ℕ):ℝ)/(2:ℝ)^n) w - Y (s*(i.val:ℝ)/(2:ℝ)^n) w)
        (fun w => Y (s*((j.val+1:ℕ):ℝ)/(2:ℝ)^n) w - Y (s*(j.val:ℝ)/(2:ℝ)^n) w) P)) :
    let A (w : Ω) := ∫ x in 0..Y s w, q * Real.exp (-q *
      (x - sSup (closure ((fun r => Y r w) '' Icc 0 s) ∩ Iio x)))
    AEMeasurable A P ∧ (∫⁻ w, ENNReal.ofReal ((A w - C)^2) ∂P) ≤ ENNReal.ofReal C := by
  dsimp only
  let A (w : Ω) := ∫ x in 0..Y s w, q * Real.exp (-q *
    (x - sSup (closure ((fun r => Y r w) '' Icc 0 s) ∩ Iio x)))
  change AEMeasurable A P ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂P) ≤ ENNReal.ofReal C
  let k (n : ℕ) := (2:ℕ)^n
  let T (n i : ℕ) := s*(i:ℝ)/(2:ℝ)^n
  let Z (n i : ℕ) (w : Ω) := Y (T n (i+1)) w - Y (T n i) w
  let W (n : ℕ) (i : Fin (k n)) (w : Ω) := 1-Real.exp (-q*Z n i w)
  have hZ (n i : ℕ) : Measurable (Z n i) := (hYm _).sub (hYm _)
  have hW (n : ℕ) (i : Fin (k n)) : Measurable (W n i) := by
    exact measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_const.mul (hZ n i)))
  have hTM (n : ℕ) : Monotone (T n) := by
    intro i j hij
    have hh : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hs.le) (by positivity)
  have hB (n : ℕ) (i : Fin (k n)) : ∀ᵐ w ∂P, 0 ≤ W n i w ∧ W n i w ≤ 1 := by
    filter_upwards [hPath] with w hw
    have hz : 0 ≤ Z n i w := sub_nonneg.mpr (hw.2.1 (hTM n (Nat.le_succ i)))
    have he : Real.exp (-q*Z n i w) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hz)
    exact ⟨sub_nonneg.mpr he,sub_le_self _ (Real.exp_pos _).le⟩
  have hI (n : ℕ) : Pairwise (fun i j : Fin (k n) => IndepFun (W n i) (W n j) P) := by
    intro i j hij
    have h := hIndep n hij
    have hc : Measurable (fun x : ℝ => 1-Real.exp (-q*x)) := by fun_prop
    exact h.comp hc hc
  have hA : ∀ᵐ w ∂P, Tendsto (fun n => ∑ i, W n i w) atTop (𝓝 (A w)) := by
    filter_upwards [hPath] with w hw
    let R (n : ℕ) := (fun i : ℕ => Y (T n i) w) '' Iic (k n)
    obtain ⟨hm,hc⟩ := dyadicSamplesFillClosedRightContinuousRangeV1 (fun t => Y t w) s hs hw.2.2
    have h0 (n : ℕ) : 0 ∈ R n := by
      refine ⟨0,by simp,rfl.trans ?_⟩
      simpa [T] using hw.1
    have hRl (n : ℕ) : R n ⊆ Ici 0 := by
      rintro _ ⟨i,hi,rfl⟩
      change 0 ≤ Y (T n i) w
      rw [← hw.1]
      exact hw.2.1 (by dsimp [T]; positivity)
    have hu : 0 ≤ Y s w := hw.1 ▸ hw.2.1 hs.le
    have hlim := chronologicalRangeEstimatorLimitFromIncreasingRangesV1 R hm h0 hRl (Y s w) q hu hq
    rw [show closure (⋃ n, R n) = closure ((fun t => Y t w) '' Icc 0 s) from hc] at hlim
    apply hlim.congr'
    apply Eventually.of_forall
    intro n
    have hp := finiteChronologicalRangeEstimatorMeshIdentityV1 (fun i => Y (T n i) w)
      (hw.2.1.comp (hTM n)) (k n) q
    have ht0 : Y (T n 0) w = 0 := by simpa [T] using hw.1
    have ht1 : T n (k n) = s := by
      unfold T k
      push_cast
      field_simp
    dsimp only at hp
    rw [ht0,ht1] at hp
    change (∫ x in 0..Y s w, q * Real.exp (-q * (x - sSup (R n ∩ Iio x)))) =
      ∑ i : Fin (k n), W n i w
    rw [hp,← Fin.sum_univ_eq_sum_range]
  have hm (n : ℕ) (i : Fin (k n)) : (∫ w, W n i w ∂P) = 1 - Real.exp (-C/(2:ℝ)^n) := by
    have hEint : Integrable (fun w => Real.exp (-q * Z n i w)) P := by
      refine (integrable_const (1:ℝ)).mono' (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hZ n i))).aestronglyMeasurable ?_
      filter_upwards [hPath] with w hw
      have hz : 0 ≤ Z n i w := sub_nonneg.mpr (hw.2.1 (hTM n (Nat.le_succ i)))
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hz
    dsimp only [W]
    rw [integral_sub (integrable_const 1) hEint]
    rw [show (∫ w, Real.exp (-q*Z n i w) ∂P) = Real.exp (-C/(2:ℝ)^n) from hExp n i]
    simp
  have hsM (n : ℕ) : (∑ i : Fin (k n), ∫ w, W n i w ∂P) =
      ((2:ℝ)^n) * (1 - Real.exp (-C/(2:ℝ)^n)) := by
    simp [hm,k,nsmul_eq_mul]
    ring
  have hAux := exponentialMeshMeansTendstoTheirRateV1 C hC
  let d (n : ℕ) := k n - 1
  have hd (n : ℕ) : d n + 1 = k n :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) n))
  have hCast (n : ℕ) : ((d n + 1:ℕ):ℝ) = (2:ℝ)^n := by
    exact_mod_cast (show d n + 1 = (2:ℕ)^n from hd n)
  have hdLim : Tendsto d atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    have hk : Tendsto k atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
    filter_upwards [tendsto_atTop.mp hk (b+1)] with n hn
    have he := hd n
    omega
  have hAm : AEMeasurable A P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (show Measurable (fun w => ∑ i, W n i w) from by fun_prop).aemeasurable) hA
  refine ⟨hAm,?_⟩
  apply independentBoundedMeshLimitSquaredErrorV1 P k W hW hB hI A C hA
  · have ht := hAux.1.comp hdLim
    apply ht.congr'
    apply Eventually.of_forall
    intro n
    change ((d n+1:ℕ):ℝ) * (1-Real.exp (-C/((d n+1:ℕ):ℝ))) =
      ∑ i : Fin (k n), ∫ w, W n i w ∂P
    rw [hCast,hsM]
  · intro n
    have ht := hAux.2 (d n)
    change ((d n+1:ℕ):ℝ) * (1-Real.exp (-C/((d n+1:ℕ):ℝ))) ≤ C at ht
    rw [hCast] at ht
    rw [hsM]
    exact ht

private theorem conditionedSurvivingClockRangeEstimatorL2AEMeasurableV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
    (R : NNReal → Set Ω)
    (hG : Monotone G) (hGm : ∀ t, G t ≤ m)
    (hZ : ∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t))
    (hR : ∀ t, @MeasurableSet Ω (G t) (R t))
    (hAnti : Antitone R) (hPos : ∀ t, P (R t) ≠ 0)
    (hReg : ∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B))
    (φ : ℝ → ℝ)
    (hφ : ∀ q : ℝ, 0 ≤ q → ∀ t : NNReal,
      (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q))
    (H : NNReal) (hH : 0 < H) (q : ℝ) (hq : 0 ≤ q)
    (hPath : ∀ᵐ w ∂((P (R H))⁻¹ • P.restrict (R H)),
      (Z 0 w).1 = 0 ∧
      Monotone (fun r : NNReal => (Z (min r H) w).1) ∧
      ∀ r : NNReal, ContinuousWithinAt (fun t : NNReal => (Z (min t H) w).1) (Ici r) r) :
    let Q := (P (R H))⁻¹ • P.restrict (R H)
    let Y (t : ℝ) (w : Ω) := ((Z (min t.toNNReal H) w).1:ℝ)
    let A (w : Ω) := ∫ x in 0..Y (H:ℝ) w, q * Real.exp (-q *
      (x - sSup (closure ((fun r => Y r w) '' Icc 0 (H:ℝ)) ∩ Iio x)))
    let C := (H:ℝ) * (φ q-φ 0)
    AEMeasurable A Q ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q) ≤ ENNReal.ofReal C := by
  dsimp only
  let Q := (P (R H))⁻¹ • P.restrict (R H)
  let Y (t : ℝ) (w : Ω) := ((Z (min t.toNNReal H) w).1:ℝ)
  let A (w : Ω) := ∫ x in 0..Y (H:ℝ) w, q * Real.exp (-q *
    (x - sSup (closure ((fun r => Y r w) '' Icc 0 (H:ℝ)) ∩ Iio x)))
  let C := (H:ℝ)*(φ q-φ 0)
  change AEMeasurable A Q ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q) ≤ ENNReal.ofReal C
  have hRm (t : NNReal) : MeasurableSet (R t) := hGm t _ (hR t)
  have hZm (t : NNReal) : Measurable (Z t) := (hZ t).mono (hGm t) le_rfl
  have hQ : IsProbabilityMeasure Q :=
    (Kyprianou.Ch06.WorkerC.conditionedKilledIncrementRegeneration
      P G Z R hG hGm hZ hR hAnti hPos hReg H).1
  letI : IsProbabilityMeasure Q := hQ
  have hY (t : ℝ) : Measurable (Y t) := NNReal.continuous_coe.measurable.comp (hZm _).fst
  have hHp : 0 < (H:ℝ) := by exact_mod_cast hH
  obtain ⟨hφpos,hCondition⟩ := conditionedSurvivalLaplaceSubtractsKillingRateV1 P Z R hRm φ hφ
  have hC : 0 ≤ C := mul_nonneg H.2 (sub_nonneg.mpr (hφpos q hq))
  have hYp : ∀ᵐ w ∂Q, Y 0 w = 0 ∧ Monotone (fun t => Y t w) ∧
      ∀ t ∈ Icc (0:ℝ) (H:ℝ), ContinuousWithinAt (fun r => Y r w) (Ici t) t := by
    filter_upwards [hPath] with w hw
    refine ⟨by simp [Y,hw.1],fun a b hab => ?_,?_⟩
    · exact_mod_cast hw.2.1 (Real.toNNReal_mono hab)
    · intro t _
      have h1 := (hw.2.2 t.toNNReal).comp continuous_real_toNNReal.continuousWithinAt
        (fun r hr => Real.toNNReal_mono hr)
      exact NNReal.continuous_coe.continuousAt.comp_continuousWithinAt h1
  let N (n : ℕ) := (2:ℕ)^n
  let a (n : ℕ) (i : Fin (N n)) := H * (i.val:NNReal)/(2:NNReal)^n
  let b (n : ℕ) (i : Fin (N n)) := H * ((i.val+1:ℕ):NNReal)/(2:NNReal)^n
  have hM (n : ℕ) (i j : ℕ) (hij : i ≤ j) :
      H * (i:NNReal)/(2:NNReal)^n ≤ H * (j:NNReal)/(2:NNReal)^n := by
    have hi : (i:NNReal) ≤ (j:NNReal) := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi zero_le) zero_le
  have hAb (n : ℕ) (i : Fin (N n)) : a n i ≤ b n i := hM n _ _ (Nat.le_succ _)
  have hBb (n : ℕ) (i : Fin (N n)) : b n i ≤ H := by
    have h := hM n (i.val+1) (N n) (Nat.succ_le_of_lt i.isLt)
    have he : H * (N n : NNReal) / (2:NNReal)^n = H := by
      dsimp [N]
      push_cast
      exact mul_div_cancel_right₀ _ (by positivity)
    rw [he] at h
    exact h
  have hSep (n : ℕ) (i j : Fin (N n)) (hij : i < j) : b n i ≤ a n j :=
    hM n _ _ (Nat.succ_le_of_lt hij)
  have hDelta (n : ℕ) (i : Fin (N n)) : ((b n i-a n i:NNReal):ℝ) = (H:ℝ)/(2:ℝ)^n := by
    rw [NNReal.coe_sub (hAb n i)]
    dsimp [a,b]
    push_cast
    ring
  have hCells (n : ℕ) :=
    (survivingRegenerativeMeshPairwiseIndependentV1
      P G Z R hG hGm hZ hR hAnti hPos hReg H (N n) (a n) (b n) (hAb n) (hBb n) (hSep n)).2
  let J (n : ℕ) (i : Fin (N n)) (w : Ω) := Z (b n i) w - Z (a n i) w
  let D (n : ℕ) (i : Fin (N n)) (w : Ω) :=
    Y ((H:ℝ)*((i.val+1:ℕ):ℝ)/(2:ℝ)^n) w - Y ((H:ℝ)*(i.val:ℝ)/(2:ℝ)^n) w
  have hYD (n : ℕ) (i : Fin (N n)) (w : Ω) :
      D n i w = ((Z (b n i) w).1:ℝ) - ((Z (a n i) w).1:ℝ) := by
    have ha : ((a n i:NNReal):ℝ).toNNReal = a n i := Real.toNNReal_coe
    have hb : ((b n i:NNReal):ℝ).toNNReal = b n i := Real.toNNReal_coe
    dsimp only [D,Y]
    rw [show (H:ℝ)*((i.val+1:ℕ):ℝ)/(2:ℝ)^n = (b n i:ℝ) by
      dsimp [b]; push_cast; rfl,
      show (H:ℝ)*(i.val:ℝ)/(2:ℝ)^n = (a n i:ℝ) by dsimp [a]; push_cast; rfl,
      ha,hb,min_eq_left ((hAb n i).trans (hBb n i)),min_eq_left (hBb n i)]
  have hD (n : ℕ) (i : Fin (N n)) : D n i =ᵐ[Q] (fun w => ((J n i w).1:ℝ)) := by
    filter_upwards [hPath] with w hw
    have hh := hw.2.1 (hAb n i)
    change (Z (min (a n i) H) w).1 ≤ (Z (min (b n i) H) w).1 at hh
    rw [min_eq_left ((hAb n i).trans (hBb n i)),min_eq_left (hBb n i)] at hh
    rw [hYD]
    change _ = (↑((Z (b n i) w).1-(Z (a n i) w).1 : NNReal):ℝ)
    rw [NNReal.coe_sub hh]
  have hJE (n : ℕ) (i : Fin (N n)) :
      (∫ w, Real.exp (-q * ((J n i w).1:ℝ)) ∂Q) = Real.exp (-C/(2:ℝ)^n) := by
    let f (x : NNReal × NNReal) := Real.exp (-q*(x.1:ℝ))
    have hf : AEStronglyMeasurable f (Q.map (J n i)) := (show Measurable f by dsimp [f]; fun_prop).aestronglyMeasurable
    have hJm : Measurable (J n i) := by
      exact (((hZm _).fst).sub (hZm _).fst).prodMk (((hZm _).snd).sub (hZm _).snd)
    change (∫ w, f (J n i w) ∂Q) = _
    rw [← integral_map hJm.aemeasurable hf]
    have hh : Q.map (J n i) = _ := (hCells n).2 i
    rw [hh,integral_map (hZm _).aemeasurable (by dsimp [f]; fun_prop)]
    change (∫ w, Real.exp (-q * ((Z (b n i-a n i) w).1:ℝ)) ∂
      ((P (R (b n i-a n i)))⁻¹ • P.restrict (R (b n i-a n i)))) = _
    rw [hCondition q hq,hDelta]
    unfold C
    congr 1
    ring
  have hDE (n : ℕ) (i : Fin (N n)) :
      (∫ w, Real.exp (-q * D n i w) ∂Q) = Real.exp (-C/(2:ℝ)^n) := by
    rw [← hJE n i]
    apply integral_congr_ae
    filter_upwards [hD n i] with w hw
    rw [hw]
  have hDI (n : ℕ) : Pairwise (fun i j : Fin (N n) => IndepFun (D n i) (D n j) Q) := by
    intro i j hij
    have h := (hCells n).1 hij
    have hf : Measurable (fun x : NNReal × NNReal => (x.1:ℝ)) :=
      NNReal.continuous_coe.measurable.comp measurable_fst
    exact (h.comp hf hf).congr (hD n i).symm (hD n j).symm
  exact chronologicalRangeEstimatorDyadicL2V1 Q Y hY (H:ℝ) q C hHp hq hC hYp hDE hDI

private theorem closedInverseRangeStrictPrefixUnaffectedBySurvivingClampV1
    (T : NNReal → WithTop NNReal) (hT : Monotone T)
    (s a : NNReal) (ha : T s = (a : WithTop NNReal))
    (x : ℝ) (hx : x ≤ (a:ℝ)) :
    let R : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧ T t = (u : WithTop NNReal)}
    let U (r : ℝ) := (((T (min r.toNNReal s)).untopD 0 : NNReal):ℝ)
    closure R ∩ Iio x = closure (U '' Icc 0 (s:ℝ)) ∩ Iio x := by
  dsimp only
  let R : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧ T t = (u : WithTop NNReal)}
  let U (r : ℝ) := (((T (min r.toNNReal s)).untopD 0 : NNReal):ℝ)
  let S := U '' Icc (0:ℝ) (s:ℝ)
  change closure R ∩ Iio x = closure S ∩ Iio x
  have hEq : R ∩ Iio x = S ∩ Iio x := by
    ext y
    constructor
    · rintro ⟨⟨t,u,hy,ht⟩,hxy⟩
      have hta : t ≤ s := by
        by_contra! hh
        have h := hT hh.le
        rw [ha,ht,WithTop.coe_le_coe] at h
        have hu : (a:ℝ) ≤ (u:ℝ) := by exact_mod_cast h
        exact (not_lt_of_ge ((hx.trans hu).trans_eq hy.symm)) hxy
      refine ⟨⟨(t:ℝ),⟨t.2,by exact_mod_cast hta⟩,?_⟩,hxy⟩
      simp [U,hy,ht,min_eq_left hta,WithTop.untopD_coe]
      exact WithTop.untopD_coe 0 u
    · rintro ⟨⟨r,hr,rfl⟩,hx'⟩
      refine ⟨?_,hx'⟩
      let t := min r.toNNReal s
      have h := hT (min_le_right r.toNNReal s)
      rw [ha] at h
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
      refine ⟨t,u,?_,hu.symm⟩
      change (↑((T t).untopD 0 : NNReal):ℝ) = (u:ℝ)
      rw [← hu,WithTop.untopD_coe]
  ext y
  constructor
  · rintro ⟨hy,hy'⟩
    have h := (isOpen_Iio.closure_inter (s := R)) ⟨hy,hy'⟩
    rw [hEq] at h
    exact ⟨closure_mono inter_subset_left h,hy'⟩
  · rintro ⟨hy,hy'⟩
    have h := (isOpen_Iio.closure_inter (s := S)) ⟨hy,hy'⟩
    rw [← hEq] at h
    exact ⟨closure_mono inter_subset_left h,hy'⟩

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (hX : IsRealLevyProcess P X)
    (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
    (R : NNReal → Set Ω)
    (hG : Monotone G) (hGm : ∀ t, G t ≤ m)
    (hZ : ∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t))
    (hR : ∀ t, @MeasurableSet Ω (G t) (R t))
    (hAnti : Antitone R) (hPos : ∀ t, P (R t) ≠ 0)
    (hAE : ∀ᵐ w ∂P, ∀ t, Z t w = ((inverseLocalTime L t w).untopD 0,0) ∧
      (w ∈ R t ↔ inverseLocalTime L t w ≠ ⊤))
    (hZ0 : ∀ᵐ w ∂P, Z 0 w = (0,0))
    (hReg : ∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B))
    (φ : ℝ → ℝ)
    (hφ : ∀ q : ℝ, 0 ≤ q → ∀ t : NNReal,
      (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q))
    (H : NNReal) (hH : 0 < H) (q : ℝ) (hq : 0 ≤ q) :
    let Q := (P (R H))⁻¹ • P.restrict (R H)
    let S (w : Ω) : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧
      inverseLocalTime L t w = (u : WithTop NNReal)}
    let A (w : Ω) := ∫ x in 0..(↑((inverseLocalTime L H w).untopD 0 : NNReal):ℝ),
      q * Real.exp (-q*(x-sSup (closure (S w) ∩ Iio x)))
    let C := (H:ℝ)*(φ q-φ 0)
    AEMeasurable A Q ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q) ≤ ENNReal.ofReal C := by
  dsimp only
  let Q := (P (R H))⁻¹ • P.restrict (R H)
  let S (w : Ω) : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧
    inverseLocalTime L t w = (u : WithTop NNReal)}
  let A (w : Ω) := ∫ x in 0..(↑((inverseLocalTime L H w).untopD 0 : NNReal):ℝ),
    q * Real.exp (-q*(x-sSup (closure (S w) ∩ Iio x)))
  let C := (H:ℝ)*(φ q-φ 0)
  change AEMeasurable A Q ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q) ≤ ENNReal.ofReal C
  have hTransfer {p : Ω → Prop} (h : ∀ᵐ w ∂P, p w) : ∀ᵐ w ∂Q, p w :=
    Measure.ae_smul_measure (ae_restrict_of_ae h) _
  have hSurv : ∀ᵐ w ∂Q, w ∈ R H :=
    Measure.ae_smul_measure (ae_restrict_mem (hGm H _ (hR H))) _
  have hPath : ∀ᵐ w ∂Q, (Z 0 w).1 = 0 ∧
      Monotone (fun r : NNReal => (Z (min r H) w).1) ∧
      ∀ r : NNReal, ContinuousWithinAt (fun t : NNReal => (Z (min t H) w).1) (Ici r) r := by
    filter_upwards [hSurv,hTransfer hAE,hTransfer hZ0,hTransfer hX.2.2.2.2] with w hw he hz hp
    have hf := (he H).2.mp hw
    have hCd := Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag X L w H hf hp
    have hE : (fun r : NNReal => (Z (min r H) w).1) =
        (fun r : NNReal => (inverseLocalTime L (min r H) w).untopD 0) := by
      funext r
      rw [(he _).1]
    refine ⟨congrArg Prod.fst hz,?_,?_⟩
    · rw [hE]
      exact hCd.1
    · rw [hE]
      exact fun r => continuous_fst.continuousAt.comp_continuousWithinAt (hCd.2.2 r).1
  obtain ⟨hM,hL2⟩ := conditionedSurvivingClockRangeEstimatorL2AEMeasurableV1
    P G Z R hG hGm hZ hR hAnti hPos hReg φ hφ H hH q hq hPath
  let Y (t : ℝ) (w : Ω) := ((Z (min t.toNNReal H) w).1:ℝ)
  let B (w : Ω) := ∫ x in 0..Y (H:ℝ) w, q * Real.exp (-q *
    (x - sSup (closure ((fun r => Y r w) '' Icc 0 (H:ℝ)) ∩ Iio x)))
  have hEq : B =ᵐ[Q] A := by
    filter_upwards [hSurv,hTransfer hAE] with w hs he
    have hh := (he H).2.mp hs
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hh
    have hMon := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1
    have hY (r : ℝ) : Y r w = (↑((inverseLocalTime L (min r.toNNReal H) w).untopD 0 : NNReal):ℝ) := by
      dsimp only [Y]
      rw [(he _).1]
    have hYY (r : ℝ) := hY r
    have hYR : (fun r => Y r w) =
      (fun r : ℝ => (↑((inverseLocalTime L (min r.toNNReal H) w).untopD 0 : NNReal):ℝ)) := funext hYY
    have hHval : Y (H:ℝ) w = (u:ℝ) := by rw [hY,Real.toNNReal_coe,min_self,← hu,WithTop.untopD_coe]
    dsimp only [B,A]
    rw [hHval,← hu,WithTop.untopD_coe,hYR]
    apply intervalIntegral.integral_congr_ae
    apply Eventually.of_forall
    intro x hx
    have hx' : x ∈ Ioc (0:ℝ) (u:ℝ) := (uIoc_of_le u.2) ▸ hx
    have hCut := closedInverseRangeStrictPrefixUnaffectedBySurvivingClampV1
      (fun r => inverseLocalTime L r w) hMon H u hu.symm x hx'.2
    dsimp only at hCut
    rw [← hCut]
  refine ⟨(show AEMeasurable B Q from hM).congr hEq,?_⟩
  have hInt : (∫⁻ w, ENNReal.ofReal ((B w-C)^2) ∂Q) =
      ∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q :=
    lintegral_congr_ae (hEq.mono (fun _ hw => congrArg (fun y => ENNReal.ofReal ((y-C)^2)) hw))
  rw [← hInt]
  exact hL2
