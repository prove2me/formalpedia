-- Prove2me | solution 1 for Kyprianou.Ch06.mixedCountPositionTransformUniqueness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:43:10.513864+00:00
-- url     : https://prove2.me/submissions/b54f869b-0f30-4d4e-ad73-76025e8e6f6f

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
open MeasureTheory Filter Set Function
open scoped Topology BigOperators
set_option autoImplicit false

/-- Bounded complex coefficients are determined by their power series on
the real interval (0,1). Extract one coefficient at a time at zero. -/
private theorem localUniqueness (a b : Nat → Complex) (C : Real) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (hb : ∀ n, ‖b n‖ ≤ C)
    (he : ∀ s : Real, 0 < s → s < 1 →
      (∑' n, (s : Complex)^n * a n) = ∑' n, (s : Complex)^n * b n) :
    ∀ n, a n = b n := by
  let r (j : Nat) : Real := 1/((j : Real)+2)
  have hr (j : Nat) : 0 < r j := by dsimp [r]; positivity
  have hr2 (j : Nat) : r j ≤ 1/2 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < (j : Real)+2)).mpr
    nlinarith [Nat.cast_nonneg (α := Real) j]
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real)
    have ht : Tendsto (fun j : Nat => j+1) atTop atTop := tendsto_add_atTop_nat 1
    simpa [r, Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h.comp ht
  have hsum (s : Real) (hs : 0 ≤ s) (hs1 : s < 1) (f : Nat → Complex)
      (hf : ∀ n, ‖f n‖ ≤ C) : Summable (fun n => (s : Complex)^n*f n) := by
    apply (summable_geometric_of_lt_one hs hs1).mul_right C |>.of_norm_bounded
    intro n
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hf n) (pow_nonneg hs _)
  have ht (f : Nat → Complex) (hf : ∀ n, ‖f n‖ ≤ C) (n : Nat) :
      Tendsto (fun j => ∑' k : Nat, (r j : Complex)^k*f (k+n)) atTop
        (𝓝 (f n)) := by
    have hlim : Tendsto (fun j => ∑' k : Nat, (r j : Complex)^k*f (k+n)) atTop
        (𝓝 (∑' k : Nat, (0 : Complex)^k*f (k+n))) := by
      apply tendsto_tsum_of_dominated_convergence
        ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : Real))
          (by norm_num : (1/2 : Real)<1)).mul_right C)
      · intro k
        exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hrlim).pow k).mul
          tendsto_const_nhds
      · filter_upwards [] with j k
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr j)]
        exact mul_le_mul (pow_le_pow_left₀ (hr j).le (hr2 j) k) (hf _) (norm_nonneg _) (by positivity)
    have hzero : (∑' k : Nat, (0 : Complex)^k*f (k+n)) = f n := by
      rw [tsum_eq_single 0]
      · simp
      · intro k hk
        rw [zero_pow hk,zero_mul]
    rwa [hzero] at hlim
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have htail (j : Nat) :
        (∑' k : Nat, (r j : Complex)^k*a (k+n)) =
          ∑' k : Nat, (r j : Complex)^k*b (k+n) := by
      have hs1 : r j < 1 := (hr2 j).trans_lt (by norm_num)
      have hh := he (r j) (hr j) hs1
      have hsa := hsum (r j) (hr j).le hs1 a ha
      have hsb := hsum (r j) (hr j).le hs1 b hb
      rw [← hsa.sum_add_tsum_nat_add n,← hsb.sum_add_tsum_nat_add n] at hh
      have hfin : (∑ k ∈ Finset.range n, (r j : Complex)^k*a k) =
          ∑ k ∈ Finset.range n, (r j : Complex)^k*b k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [ih k (Finset.mem_range.mp hk)]
      rw [hfin] at hh
      have ht' := add_left_cancel hh
      simp_rw [pow_add, mul_assoc, mul_left_comm ((r j : Complex)^_) ((r j : Complex)^n)] at ht'
      rw [tsum_mul_left,tsum_mul_left] at ht'
      exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast (ne_of_gt (hr j)))) ht'
    have ha' := ht a ha n
    have hb' := ht b hb n
    exact tendsto_nhds_unique ha' (hb'.congr fun j => (htail j).symm)


/-- The mixed probability generating and Fourier transform determines a
probability measure on nonnegative integer time and real position. -/
theorem solution (mu nu : Measure (Nat × Real))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (h : ∀ s theta : Real, 0 < s → s < 1 →
      (∫ z, (s : Complex)^z.1 * Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂mu) =
      ∫ z, (s : Complex)^z.1 * Complex.exp (Complex.I*(↑(theta*z.2) : Complex)) ∂nu) :
    mu = nu := by
  let A (n : Nat) : Set (Nat × Real) := {z | z.1=n}
  have hA (n : Nat) : MeasurableSet (A n) := measurable_fst (measurableSet_singleton n)
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hi hj => hij ((show z.1=i from hi).symm.trans (show z.1=j from hj))
  have hu : (⋃ n, A n) = univ := by
    ext z
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨z.1,rfl⟩
  let slice (m : Measure (Nat × Real)) (n : Nat) := (m.restrict (A n)).map Prod.snd
  let f (theta : Real) (x : Real) := Complex.exp (Complex.I*(↑(theta*x) : Complex))
  have hf (theta : Real) : Measurable (f theta) := by dsimp [f]; fun_prop
  have hnorm (theta x : Real) : ‖f theta x‖ = 1 := by
    simp [f,Complex.norm_exp,Complex.mul_re]
  have hbound (m : Measure (Nat × Real)) [IsProbabilityMeasure m] (theta : Real) (n : Nat) :
      ‖∫ x, f theta x ∂slice m n‖ ≤ 1 := by
    calc
      _ ≤ ∫ x, ‖f theta x‖ ∂slice m n := norm_integral_le_integral_norm _
      _ = ((m (A n)).toReal) := by
        simp_rw [hnorm]
        rw [integral_const,measureReal_def]
        simp [slice,Measure.map_apply measurable_snd MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ]
      _ ≤ 1 := by
        have hh := ENNReal.toReal_mono (by simp : m univ ≠ ⊤) (measure_mono (subset_univ (A n)))
        simpa using hh
  have hseries (m : Measure (Nat × Real)) [IsProbabilityMeasure m] (s theta : Real)
      (hs : 0 < s) (hs1 : s < 1) :
      (∫ z, (s : Complex)^z.1*f theta z.2 ∂m) =
        ∑' n, (s : Complex)^n*(∫ x, f theta x ∂slice m n) := by
    let g (z : Nat × Real) := (s : Complex)^z.1*f theta z.2
    have hg : Measurable g := ((measurable_of_countable (fun n : Nat => (s : Complex)^n)).comp measurable_fst).mul ((hf theta).comp measurable_snd)
    have hi : Integrable g m := (integrable_const (1 : Real)).mono'
      hg.aestronglyMeasurable (Eventually.of_forall fun z => by
        dsimp [g]
        rw [norm_mul,hnorm,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
        exact pow_le_one₀ hs.le hs1.le)
    have hh := integral_iUnion hA hd (hi.integrableOn (s := ⋃ n, A n))
    rw [hu,Measure.restrict_univ] at hh
    change (∫ z, g z ∂m) = _
    rw [hh]
    apply tsum_congr
    intro n
    have he : (∫ z in A n, g z ∂m) =
        ∫ z in A n, (s : Complex)^n*f theta z.2 ∂m :=
      setIntegral_congr_fun (hA n) (fun z hz => by
        have hz' : z.1=n := hz
        simp [g,hz'])
    rw [he,integral_const_mul]
    congr 1
    exact (integral_map measurable_snd.aemeasurable (hf theta).aestronglyMeasurable).symm
  have hslice (n : Nat) : slice mu n = slice nu n := by
    apply Measure.ext_of_charFun
    funext theta
    have hh := localUniqueness (fun k => ∫ x, f theta x ∂slice mu k)
      (fun k => ∫ x, f theta x ∂slice nu k) 1 (by norm_num)
      (hbound mu theta) (hbound nu theta) (fun s hs hs1 => by
        rw [← hseries mu s theta hs hs1,← hseries nu s theta hs hs1]
        exact h s theta hs hs1) n
    simpa [charFun_apply_real,f,mul_comm] using hh
  apply Measure.ext
  intro B hB
  let C (n : Nat) : Set (Nat × Real) := B ∩ A n
  have hm (n : Nat) : MeasurableSet (C n) := hB.inter (hA n)
  have hdis : Pairwise (Disjoint on C) := by
    intro i j hij
    exact (hd hij).mono inter_subset_right inter_subset_right
  have hcover : B = ⋃ n, C n := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨z.1,hz,rfl⟩
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact hn.1
  rw [hcover,measure_iUnion hdis hm,measure_iUnion hdis hm]
  apply tsum_congr
  intro n
  let D : Set Real := (fun x => (n,x)) ⁻¹' B
  have hD : MeasurableSet D := (measurable_const.prodMk measurable_id) hB
  have hEq : C n = Prod.snd ⁻¹' D ∩ A n := by
    ext z
    constructor
    · rintro ⟨hz,hn⟩
      have hn' : z.1=n := hn
      exact ⟨by simpa [D,← hn'] using hz,hn⟩
    · rintro ⟨hz,hn⟩
      have hn' : z.1=n := hn
      exact ⟨by simpa [D,← hn'] using hz,hn⟩
  rw [hEq,← Measure.restrict_apply (measurable_snd hD),← Measure.restrict_apply (measurable_snd hD),
    ← Measure.map_apply measurable_snd hD,← Measure.map_apply measurable_snd hD]
  exact congrArg (fun m : Measure Real => m D) (hslice n)
