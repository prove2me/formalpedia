-- Prove2me | solution 1 for PersuasionStopping.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:40:29.339465+00:00
-- url     : https://prove2.me/submissions/acd37e4e-e1d3-4de2-9cd1-2a0827fa633c

import Mathlib
import Definitions.hex_5b.hex_7b.Def_PersuasionStopping_Continuum

open MeasureTheory Set Filter Topology Real
open scoped ENNReal BoundedContinuousFunction
open PersuasionStopping
open Classical

/-! ## Section 0: Probability beliefs on `[0, 1]`, step approximations, Giry measurability, 1D Jensen, MPS identity -/

private def isBel (ν : Measure ℝ) : Prop :=
  ν univ = 1 ∧ ν (Icc 0 1)ᶜ = 0

private lemma isBelief_iff_isBel (ν : Measure ℝ) : IsBelief ν ↔ isBel ν := by
  simp only [IsBelief, isBel, isProbabilityMeasure_iff]

private lemma isBel_measurableSet : MeasurableSet {ν : Measure ℝ | isBel ν} := by
  have hm1 : Measurable (fun ν : Measure ℝ => ν univ) := Measure.measurable_coe MeasurableSet.univ
  have hm2 : Measurable (fun ν : Measure ℝ => ν (Icc (0 : ℝ) 1)ᶜ) :=
    Measure.measurable_coe measurableSet_Icc.compl
  exact (hm1 (measurableSet_singleton 1)).inter (hm2 (measurableSet_singleton 0))

private noncomputable def clamp01 (θ : ℝ) : ℝ := max 0 (min 1 θ)

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01_mem_Icc (θ : ℝ) : clamp01 θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_of_mem {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : clamp01 θ = θ := by
  simp [clamp01, min_eq_right hθ.2, max_eq_right hθ.1]

private noncomputable def clamp01BCF : ℝ →ᵇ ℝ where
  toContinuousMap := ⟨clamp01, continuous_clamp01⟩
  map_bounded' := ⟨1, fun x y => by
    rw [Real.dist_eq, abs_le]
    have hx := clamp01_mem_Icc x
    have hy := clamp01_mem_Icc y
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]⟩

private noncomputable def mpsTestBCF (m : ℝ) : ℝ →ᵇ ℝ where
  toContinuousMap :=
    ⟨fun θ => max (m - clamp01 θ) 0, (continuous_const.sub continuous_clamp01).max continuous_const⟩
  map_bounded' := ⟨|m| + 1, fun x y => by
    rw [Real.dist_eq, abs_le]
    have hx := clamp01_mem_Icc x
    have hy := clamp01_mem_Icc y
    have hbx : 0 ≤ max (m - clamp01 x) 0 ∧ max (m - clamp01 x) 0 ≤ |m| + 1 := by
      refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
      linarith [le_abs_self m, hx.1]
    have hby : 0 ≤ max (m - clamp01 y) 0 ∧ max (m - clamp01 y) 0 ≤ |m| + 1 := by
      refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
      linarith [le_abs_self m, hy.1]
    constructor <;> linarith⟩

private lemma meanOf_eq_integral_clamp01 {ν : Measure ℝ} (hν : isBel ν) :
    meanOf ν = ∫ θ, clamp01 θ ∂ν := by
  refine integral_congr_ae ?_
  have hae : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hν.2
  exact hae.mono fun θ hθ => (clamp01_eq_of_mem hθ).symm

private lemma meanOf_mem_Icc {ν : Measure ℝ} (hν : isBel ν) :
    meanOf ν ∈ Icc (0 : ℝ) 1 := by
  haveI : IsProbabilityMeasure ν := ((isBelief_iff_isBel ν).2 hν).1
  have hae : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hν.2
  have hint : Integrable (fun θ : ℝ => θ) ν := by
    refine Integrable.of_bound continuous_id.measurable.aestronglyMeasurable 1 (hae.mono fun θ hθ => ?_)
    rw [Real.norm_of_nonneg hθ.1]; exact hθ.2
  refine ⟨integral_nonneg_of_ae (hae.mono fun _ h => h.1), ?_⟩
  calc ∫ θ, θ ∂ν ≤ ∫ _θ, (1 : ℝ) ∂ν :=
        integral_mono_ae hint (integrable_const 1) (hae.mono fun _ h => h.2)
    _ = 1 := by simp

private def stepSet (N k : ℕ) : Set ℝ :=
  if k = 0 then Icc 0 (1 / ((N : ℝ) + 1))
  else Ioc ((k : ℝ) / ((N : ℝ) + 1)) (((k : ℝ) + 1) / ((N : ℝ) + 1))

private lemma measurableSet_stepSet (N k : ℕ) : MeasurableSet (stepSet N k) := by
  by_cases hk : k = 0 <;> simp [stepSet, hk, measurableSet_Icc, measurableSet_Ioc]

private noncomputable def stepFn (φ : ℝ → ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (stepSet N k).indicator (fun _ => φ ((k : ℝ) / ((N : ℝ) + 1))) θ

private lemma stepSet_unique {N : ℕ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∃! k ∈ Finset.range (N + 1), θ ∈ stepSet N k := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_cases h0 : θ ≤ 1 / ((N : ℝ) + 1)
  · refine ⟨0, ⟨Finset.mem_range.2 (Nat.succ_pos N), ?_⟩, fun k ⟨_, hk⟩ => ?_⟩
    · simpa [stepSet, hθ.1] using h0
    · by_contra hk0
      simp only [stepSet, if_neg hk0, mem_Ioc] at hk
      have h1 : 1 / ((N : ℝ) + 1) ≤ (k : ℝ) / ((N : ℝ) + 1) := by
        refine div_le_div_of_nonneg_right ?_ hNpos.le
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
      linarith
  · have hθpos : 1 / ((N : ℝ) + 1) < θ := lt_of_not_ge h0
    let m : ℕ := Nat.ceil (θ * ((N : ℝ) + 1)) - 1
    have hprod_gt : (1 : ℝ) < θ * ((N : ℝ) + 1) := (div_lt_iff₀ hNpos).1 hθpos |>.trans_eq (by ring)
    have hprod_le : θ * ((N : ℝ) + 1) ≤ (N : ℝ) + 1 := by nlinarith [hθ.2]
    have hceil_ge2 : 2 ≤ Nat.ceil (θ * ((N : ℝ) + 1)) := by
      by_contra hlt
      have hle1 : Nat.ceil (θ * ((N : ℝ) + 1)) ≤ 1 := Nat.lt_succ_iff.1 (not_le.1 hlt)
      have : θ * ((N : ℝ) + 1) ≤ 1 := (Nat.le_ceil _).trans (by exact_mod_cast hle1)
      linarith
    have hm_pos : m ≠ 0 := by omega
    have hm_lt : m < N + 1 := by
      have hceil_le : Nat.ceil (θ * ((N : ℝ) + 1)) ≤ N + 1 := Nat.ceil_le.2 (by exact_mod_cast hprod_le)
      omega
    have hm_add : (m : ℝ) + 1 = (Nat.ceil (θ * ((N : ℝ) + 1)) : ℝ) := by
      have : m + 1 = Nat.ceil (θ * ((N : ℝ) + 1)) := by omega
      exact_mod_cast this
    have hlt_ceil : (m : ℝ) < θ * ((N : ℝ) + 1) := by
      by_contra hle
      have hle' : θ * ((N : ℝ) + 1) ≤ (m : ℝ) := not_lt.1 hle
      have : Nat.ceil (θ * ((N : ℝ) + 1)) ≤ m := Nat.ceil_le.2 hle'
      omega
    have hle_ceil : θ * ((N : ℝ) + 1) ≤ (m : ℝ) + 1 := by
      rw [hm_add]; exact Nat.le_ceil _
    have hm_mem : θ ∈ stepSet N m := by
      simp only [stepSet, if_neg hm_pos, mem_Ioc]
      exact ⟨(div_lt_iff₀ hNpos).2 hlt_ceil, (le_div_iff₀ hNpos).2 hle_ceil⟩
    refine ⟨m, ⟨Finset.mem_range.2 hm_lt, hm_mem⟩, fun k ⟨_, hk⟩ => ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; simp only [stepSet, ↓reduceIte, mem_Icc, one_div] at hk
      rw [one_div] at hθpos; linarith
    · simp only [stepSet, if_neg hk0, mem_Ioc] at hk
      have hk_lt : (k : ℝ) < (m : ℝ) + 1 := by
        have h2 : θ ≤ ((m : ℝ) + 1) / ((N : ℝ) + 1) := (le_div_iff₀ hNpos).2 hle_ceil
        exact (div_lt_div_iff_of_pos_right hNpos).1 (hk.1.trans_le h2)
      have hm_lt' : (m : ℝ) < (k : ℝ) + 1 := by
        have h1 : (m : ℝ) / ((N : ℝ) + 1) < θ := (div_lt_iff₀ hNpos).2 hlt_ceil
        exact (div_lt_div_iff_of_pos_right hNpos).1 (h1.trans_le hk.2)
      have hkm1 : k < m + 1 := by exact_mod_cast hk_lt
      have hmk1 : m < k + 1 := by exact_mod_cast hm_lt'
      omega

private lemma stepFn_approx (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Icc 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ ∈ Icc (0 : ℝ) 1, |stepFn φ N θ - φ θ| ≤ ε := by
  have huc : UniformContinuousOn φ (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous hφ
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨N₀, fun N hN θ hθ => ?_⟩
  obtain ⟨k, ⟨hk_mem, hk_in⟩, hk_uniq⟩ := stepSet_unique (N := N) hθ
  have hstep_eq : stepFn φ N θ = φ ((k : ℝ) / ((N : ℝ) + 1)) := by
    rw [stepFn, Finset.sum_eq_single k]
    · simp [Set.indicator_of_mem hk_in]
    · intro j hj hjne
      have hj_not : θ ∉ stepSet N j := fun h => hjne (hk_uniq j ⟨hj, h⟩)
      simp [Set.indicator_of_notMem hj_not]
    · intro hk_not; exact absurd hk_mem hk_not
  rw [hstep_eq]
  have hk_range : (k : ℝ) / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := by
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 := by
      have : k < N + 1 := Finset.mem_range.1 hk_mem
      exact_mod_cast this.le
    exact ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le, (div_le_one hNpos).2 hk_le⟩
  have hdist : dist ((k : ℝ) / ((N : ℝ) + 1)) θ < δ := by
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : 1 / ((N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN)
    have hdiff : |((k : ℝ) / ((N : ℝ) + 1)) - θ| ≤ 1 / ((N : ℝ) + 1) := by
      by_cases hk0 : k = 0
      · subst hk0; simp only [stepSet, ↓reduceIte, mem_Icc, Nat.cast_zero, zero_div, zero_sub,
          abs_neg] at hk_in ⊢
        rw [abs_of_nonneg hk_in.1]; exact hk_in.2
      · simp only [stepSet, if_neg hk0, mem_Ioc] at hk_in
        rw [abs_le]
        constructor
        · have : ((k : ℝ) + 1) / ((N : ℝ) + 1) - (k : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) := by ring
          linarith [hk_in.2]
        · linarith [hk_in.1, show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
    rw [Real.dist_eq]
    exact hdiff.trans_lt (h1.trans_lt hN₀)
  exact (hδ_spec _ hk_range θ hθ hdist).le

private lemma integrable_stepFn (φ : ℝ → ℝ) (N : ℕ) {ν : Measure ℝ} [IsFiniteMeasure ν] :
    Integrable (stepFn φ N) ν := by
  unfold stepFn
  exact integrable_finsetSum _ fun k _ => (integrable_const _).indicator (measurableSet_stepSet N k)

private lemma integral_stepFn (φ : ℝ → ℝ) (N : ℕ) {ν : Measure ℝ} [IsFiniteMeasure ν] :
    ∫ θ, stepFn φ N θ ∂ν =
      ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) * ν.real (stepSet N k) := by
  unfold stepFn
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator (measurableSet_stepSet N k), setIntegral_const, smul_eq_mul, mul_comm]
  · intro k _
    exact (integrable_const _).indicator (measurableSet_stepSet N k)

private noncomputable def belEval (φ : ℝ → ℝ) (ν : Measure ℝ) : ℝ :=
  if isBel ν then ∫ θ, φ θ ∂ν else 0

private lemma belEval_stepFn_eq (φ : ℝ → ℝ) (N : ℕ) (ν : Measure ℝ) :
    belEval (stepFn φ N) ν =
      ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
        (if isBel ν then ν.real (stepSet N k) else 0) := by
  by_cases hν : isBel ν
  · haveI : IsProbabilityMeasure ν := ((isBelief_iff_isBel ν).2 hν).1
    simp only [belEval, if_pos hν, integral_stepFn, Finset.mul_sum]
  · simp [belEval, hν]

private lemma integrable_belEval_stepFn {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Ω → Measure ℝ} (hm : Measurable μ) (φ : ℝ → ℝ) (N : ℕ) :
    Integrable (fun ω => belEval (stepFn φ N) (μ ω)) P := by
  have heq : (fun ω => belEval (stepFn φ N) (μ ω)) = fun ω =>
      ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
        (if isBel (μ ω) then (μ ω).real (stepSet N k) else 0) :=
    funext fun ω => belEval_stepFn_eq φ N (μ ω)
  rw [heq]
  refine integrable_finsetSum _ fun k _ => Integrable.const_mul ?_ _
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
  · exact ((Measurable.ite isBel_measurableSet
      ((Measure.measurable_coe (measurableSet_stepSet N k)).ennreal_toReal)
      measurable_const).comp hm).aestronglyMeasurable
  · split_ifs with hbel
    · haveI : IsProbabilityMeasure (μ ω) := ((isBelief_iff_isBel _).2 hbel).1
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    · norm_num

private lemma measurable_belEval {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Measurable (belEval φ) := by
  have hm_approx : ∀ N : ℕ, Measurable (belEval (stepFn φ N)) := by
    intro N
    have heq : belEval (stepFn φ N) = fun ν : Measure ℝ =>
        ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
          (if isBel ν then ν.real (stepSet N k) else 0) :=
      funext (belEval_stepFn_eq φ N)
    rw [heq]
    refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
    exact Measurable.ite isBel_measurableSet
      ((Measure.measurable_coe (measurableSet_stepSet N k)).ennreal_toReal) measurable_const
  refine measurable_of_tendsto_metrizable hm_approx (tendsto_pi_nhds.2 fun ν => ?_)
  by_cases hν : isBel ν
  · haveI : IsProbabilityMeasure ν := ((isBelief_iff_isBel ν).2 hν).1
    have hae : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hν.2
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
    have hφ_int : Integrable φ ν := by
      refine Integrable.of_bound hφ.measurable.aestronglyMeasurable B (hae.mono fun θ hθ => ?_)
      exact hB θ hθ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := stepFn_approx φ hφ.continuousOn (ε / 2) (by linarith)
    refine ⟨N₀, fun N hN => ?_⟩
    simp only [belEval, if_pos hν, Real.dist_eq]
    have hstep_int : Integrable (stepFn φ N) ν := integrable_stepFn φ N
    have hdiff : |∫ θ, stepFn φ N θ ∂ν - ∫ θ, φ θ ∂ν| ≤ ε / 2 := by
      rw [← integral_sub hstep_int hφ_int]
      calc |∫ θ, (stepFn φ N θ - φ θ) ∂ν|
          ≤ ∫ θ, |stepFn φ N θ - φ θ| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _θ, (ε / 2) ∂ν :=
            integral_mono_ae (hstep_int.sub hφ_int).abs (integrable_const _)
              (hae.mono fun θ hθ => hN₀ N hN θ hθ)
        _ = ε / 2 := by simp
    exact hdiff.trans_lt (by linarith)
  · simp [belEval, hν]

private lemma belEval_bound {φ : ℝ →ᵇ ℝ} {ν : Measure ℝ} : |belEval φ ν| ≤ ‖φ‖ := by
  by_cases hν : isBel ν
  · haveI : IsProbabilityMeasure ν := ((isBelief_iff_isBel ν).2 hν).1
    simp only [belEval, if_pos hν]
    calc |∫ θ, φ θ ∂ν| ≤ ∫ θ, |φ θ| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, ‖φ‖ ∂ν := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun θ => by
              dsimp only; rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm θ)
      _ = ‖φ‖ := by simp
  · simp [belEval, hν, norm_nonneg]

private lemma convexOn_Icc_integral_le {α : Type} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc (0 : ℝ) 1) φ)
    {X : α → ℝ} (hX : ∀ᵐ ω ∂ν, X ω ∈ Icc (0 : ℝ) 1)
    (hXi : Integrable X ν) (hφi : Integrable (fun ω => φ (X ω)) ν) :
    φ (∫ ω, X ω ∂ν) ≤ ∫ ω, φ (X ω) ∂ν := by
  let x₀ : ℝ := ∫ ω, X ω ∂ν
  have hx₀_mem : x₀ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg_of_ae (hX.mono fun _ h => h.1), ?_⟩
    calc ∫ ω, X ω ∂ν ≤ ∫ _ω, (1 : ℝ) ∂ν :=
          integral_mono_ae hXi (integrable_const 1) (hX.mono fun _ h => h.2)
      _ = 1 := by simp
  by_cases h0 : x₀ = 0
  · have hzero : X =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hX.mono fun _ h => h.1) hXi).1 h0
    have hφeq : (fun ω => φ (X ω)) =ᵐ[ν] fun _ => φ 0 := hzero.mono fun ω hω => by simp [hω]
    change φ x₀ ≤ ∫ ω, φ (X ω) ∂ν
    rw [integral_congr_ae hφeq, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul, h0]
  · by_cases h1 : x₀ = 1
    · have hnonneg : ∀ᵐ ω ∂ν, 0 ≤ 1 - X ω := hX.mono fun _ h => sub_nonneg.2 h.2
      have hint1 : Integrable (fun ω => 1 - X ω) ν := (integrable_const 1).sub hXi
      have heq0 : ∫ ω, (1 - X ω) ∂ν = 0 := by
        rw [integral_sub (integrable_const 1) hXi]
        simp [x₀, h1]
      have hzero : (fun ω => 1 - X ω) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg hint1).1 heq0
      have hone : X =ᵐ[ν] fun _ => (1 : ℝ) := hzero.mono fun ω hω => by
        simp only [Pi.zero_apply] at hω
        linarith
      have hφeq : (fun ω => φ (X ω)) =ᵐ[ν] fun _ => φ 1 := hone.mono fun ω hω => by simp [hω]
      change φ x₀ ≤ ∫ ω, φ (X ω) ∂ν
      rw [integral_congr_ae hφeq, integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul, h1]
    · have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_mem.1 (Ne.symm h0)
      have hx₀_lt1 : x₀ < 1 := lt_of_le_of_ne hx₀_mem.2 h1
      let S : Set ℝ := {s : ℝ | ∃ u ∈ Ico (0 : ℝ) x₀, s = (φ x₀ - φ u) / (x₀ - u)}
      have hS_ne : S.Nonempty := ⟨(φ x₀ - φ 0) / (x₀ - 0), 0, ⟨le_rfl, hx₀_pos⟩, rfl⟩
      have hS_bdd : ∀ v ∈ Ioc x₀ 1, ∀ s ∈ S, s ≤ (φ v - φ x₀) / (v - x₀) := by
        rintro v ⟨hxv, hv1⟩ s ⟨u, ⟨hu0, hux⟩, rfl⟩
        have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hux.le.trans hx₀_mem.2⟩
        have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨hx₀_mem.1.trans hxv.le, hv1⟩
        exact hφ.slope_mono_adjacent hu_mem hv_mem hux hxv
      have hS_bddAbove : BddAbove S := ⟨(φ 1 - φ x₀) / (1 - x₀), hS_bdd 1 ⟨hx₀_lt1, le_rfl⟩⟩
      let c : ℝ := sSup S
      have hline : ∀ x ∈ Icc (0 : ℝ) 1, φ x₀ + c * (x - x₀) ≤ φ x := by
        intro x hx
        rcases lt_trichotomy x x₀ with hlt | rfl | hgt
        · have hle_c : (φ x₀ - φ x) / (x₀ - x) ≤ c :=
            le_csSup hS_bddAbove ⟨x, ⟨hx.1, hlt⟩, rfl⟩
          have hpos : 0 < x₀ - x := sub_pos.2 hlt
          have hmul : φ x₀ - φ x ≤ c * (x₀ - x) := (div_le_iff₀ hpos).1 hle_c
          linarith
        · simp
        · have hc_le : c ≤ (φ x - φ x₀) / (x - x₀) := csSup_le hS_ne (hS_bdd x ⟨hgt, hx.2⟩)
          have hpos : 0 < x - x₀ := sub_pos.2 hgt
          have hmul : c * (x - x₀) ≤ φ x - φ x₀ := (le_div_iff₀ hpos).1 hc_le
          linarith
      have hint_line : Integrable (fun ω => φ x₀ + c * (X ω - x₀)) ν :=
        (integrable_const _).add (Integrable.const_mul (hXi.sub (integrable_const _)) c)
      have h_int_line : ∫ ω, (φ x₀ + c * (X ω - x₀)) ∂ν = φ x₀ := by
        have hsum := integral_add (integrable_const (φ x₀)) (Integrable.const_mul (hXi.sub (integrable_const x₀)) c)
        simpa [x₀, integral_const_mul, integral_sub hXi (integrable_const x₀)] using hsum
      calc φ x₀ = ∫ ω, (φ x₀ + c * (X ω - x₀)) ∂ν := h_int_line.symm
        _ ≤ ∫ ω, φ (X ω) ∂ν := integral_mono_ae hint_line hφi (hX.mono fun ω hω => hline _ hω)

private lemma mps_identity {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Icc 0 1)ᶜ = 0)
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..m, ν.real (Icc 0 x) = ∫ θ, max (m - θ) 0 ∂ν := by
  rw [intervalIntegral.integral_of_le hm.1]
  let F : ℝ → ℝ → ℝ := fun x θ => if 0 ≤ θ ∧ θ ≤ x then (1 : ℝ) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    have hS : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
      (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_fst) |>.measurableSet
    exact measurable_const.ite hS measurable_const
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 m)).prod ν) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    dsimp [Function.uncurry, F]
    split_ifs <;> norm_num
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hL : ∫ x in Ioc 0 m, ν.real (Icc 0 x) = ∫ x in Ioc 0 m, ∫ θ, F x θ ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    have heq : (fun θ => F x θ) = (Icc (0 : ℝ) x).indicator (fun _ => (1 : ℝ)) := by
      ext θ; simp [F, Set.indicator, mem_Icc]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
  have hR : ∫ θ, (∫ x in Ioc 0 m, F x θ) ∂ν = ∫ θ, max (m - θ) 0 ∂ν := by
    refine integral_congr_ae ?_
    have hae : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hν
    refine hae.mono fun θ hθ => ?_
    by_cases hθm : θ < m
    · have hae_x : (fun x => F x θ) =ᵐ[volume.restrict (Ioc 0 m)]
          (Ioc θ m).indicator (fun _ => (1 : ℝ)) := by
        have hnull : (volume.restrict (Ioc 0 m)) {θ} = 0 := by
          rw [← nonpos_iff_eq_zero]
          exact (Measure.restrict_apply_le _ _).trans_eq (measure_singleton θ)
        have hne : ∀ᵐ x ∂(volume.restrict (Ioc 0 m)), x ≠ θ := by
          rw [ae_iff]; simpa using hnull
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with x hx hneθ
        simp only [F, mem_Ioc] at hx ⊢
        by_cases hlt : θ < x
        · simp [hθ.1, hlt.le, Set.indicator_of_mem (show x ∈ Ioc θ m from ⟨hlt, hx.2⟩)]
        · have hnot : ¬ θ ≤ x := fun h => hlt (lt_of_le_of_ne h hneθ.symm)
          simp [hnot, Set.indicator_of_notMem (show x ∉ Ioc θ m from fun h => hlt h.1)]
      dsimp only
      rw [integral_congr_ae hae_x, integral_indicator measurableSet_Ioc, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply measurableSet_Ioc]
      have hinter : Ioc θ m ∩ Ioc 0 m = Ioc θ m :=
        Set.inter_eq_left.2 fun x hx => ⟨hθ.1.trans_lt hx.1, hx.2⟩
      rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hθm.le),
        max_eq_left (sub_nonneg.2 hθm.le)]
    · have hmθ : m ≤ θ := not_lt.1 hθm
      have hae_zero : (fun x => F x θ) =ᵐ[volume.restrict (Ioc 0 m)] fun _ => (0 : ℝ) := by
        have hnull : (volume.restrict (Ioc 0 m)) {m} = 0 := by
          rw [← nonpos_iff_eq_zero]
          exact (Measure.restrict_apply_le _ _).trans_eq (measure_singleton m)
        have hne : ∀ᵐ x ∂(volume.restrict (Ioc 0 m)), x ≠ m := by
          rw [ae_iff]; simpa using hnull
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with x hx hnem
        have hxlt : x < m := lt_of_le_of_ne hx.2 hnem
        have hnot : ¬ θ ≤ x := not_le.2 (hxlt.trans_le hmθ)
        simp [F, hnot]
      dsimp only
      rw [integral_congr_ae hae_zero, integral_zero, max_eq_right (sub_nonpos.2 hmθ)]
  rw [hL, hswap, hR]


/-! ## Section 1: Forward Direction (`InDeltaMu0B f → InDeltaMu0 (meanProj f) ∧ MPS (meanProj f)`) -/

private lemma lemma_7_fw (C : ContModel) (hμ0 : IsProbabilityMeasure C.μ0)
    (hμ0s : C.μ0 (Icc 0 1)ᶜ = 0)
    (f : Measure (Measure ℝ × ℝ)) (hf : C.InDeltaMu0B f) :
    C.InDeltaMu0 (meanProj f) ∧ C.MPS (meanProj f) := by
  haveI : IsProbabilityMeasure f := hf.1
  have hae_bel : ∀ᵐ p : Measure ℝ × ℝ ∂f, isBel p.1 :=
    hf.2.1.mono fun p hp => (isBelief_iff_isBel _).1 hp.1
  have hae_mem : ∀ᵐ p : Measure ℝ × ℝ ∂f, isBel p.1 ∧ p.2 ∈ C.T :=
    hf.2.1.mono fun p hp => ⟨(isBelief_iff_isBel _).1 hp.1, hp.2⟩
  have h_aem_proj : AEMeasurable (fun p : Measure ℝ × ℝ => (meanOf p.1, p.2)) f := by
    have hm1 : Measurable (fun p : Measure ℝ × ℝ => belEval clamp01 p.1) :=
      (measurable_belEval continuous_clamp01).comp measurable_fst
    have hae1 : (fun p : Measure ℝ × ℝ => meanOf p.1) =ᵐ[f] fun p => belEval clamp01 p.1 :=
      hae_bel.mono fun p hp => by simp [belEval, hp, meanOf_eq_integral_clamp01 hp]
    exact (hm1.aemeasurable.congr hae1.symm).prodMk measurable_snd.aemeasurable
  let g := meanProj f
  have hg_prob : IsProbabilityMeasure g := Measure.isProbabilityMeasure_map h_aem_proj
  have hg_dm : g C.Dmᶜ = 0 := by
    dsimp only [g, meanProj, ContModel.Dm, ContModel.T]
    rw [Measure.map_apply_of_aemeasurable h_aem_proj (isClosed_Icc.prod isClosed_Icc).measurableSet.compl]
    have hnull : (fun p : Measure ℝ × ℝ => (meanOf p.1, p.2)) ⁻¹'
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 C.Tbar)ᶜ =ᵐ[f] (∅ : Set (Measure ℝ × ℝ)) := by
      rw [eventuallyEq_empty]
      exact hae_mem.mono fun p hp hnot => hnot ⟨meanOf_mem_Icc hp.1, hp.2⟩
    rw [measure_congr hnull, measure_empty]
  have h_bary_bcf : ∀ φ : ℝ →ᵇ ℝ, ∫ p : Measure ℝ × ℝ, belEval φ p.1 ∂f = ∫ θ, φ θ ∂C.μ0 := by
    intro φ
    have h_int_f : Integrable (fun p : Measure ℝ × ℝ => belEval φ p.1) f :=
      Integrable.of_bound ((measurable_belEval φ.continuous).comp measurable_fst).aestronglyMeasurable
        ‖φ‖ (Eventually.of_forall fun _ => belEval_bound)
    have h_int_0 : Integrable φ C.μ0 :=
      Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
        (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact φ.norm_coe_le_norm θ)
    have hae0 : ∀ᵐ θ ∂C.μ0, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hμ0s
    have h_eps : ∀ ε > 0, |∫ p, belEval φ p.1 ∂f - ∫ θ, φ θ ∂C.μ0| ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := stepFn_approx φ φ.continuous.continuousOn (ε / 2) (by linarith)
      have hN_spec := hN N le_rfl
      have hstep_int : Integrable (fun p : Measure ℝ × ℝ => belEval (stepFn φ N) p.1) f :=
        integrable_belEval_stepFn measurable_fst φ N
      have hstep_eq : ∫ p, belEval (stepFn φ N) p.1 ∂f = ∫ θ, stepFn φ N θ ∂C.μ0 := by
        have heq : (fun p : Measure ℝ × ℝ => belEval (stepFn φ N) p.1) = fun p =>
            ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1)) *
              (if isBel p.1 then p.1.real (stepSet N k) else 0) :=
          funext fun p => belEval_stepFn_eq φ N p.1
        have h_term : ∀ k ∈ Finset.range (N + 1),
            Integrable (fun p : Measure ℝ × ℝ => φ ((k : ℝ) / ((N : ℝ) + 1)) *
              (if isBel p.1 then p.1.real (stepSet N k) else 0)) f := fun k _ =>
          Integrable.const_mul (Integrable.of_bound
            (((Measurable.ite isBel_measurableSet
              ((Measure.measurable_coe (measurableSet_stepSet N k)).ennreal_toReal)
              measurable_const).comp measurable_fst).aestronglyMeasurable) 1
            (Eventually.of_forall fun p => by
              dsimp only [Function.comp]
              split_ifs with hbel
              · haveI := ((isBelief_iff_isBel _).2 hbel).1
                simp only [← measureReal_def]
                rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
              · norm_num)) _
        rw [heq, integral_finsetSum _ h_term, integral_stepFn]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
        congr 1
        have hae : (fun p : Measure ℝ × ℝ => if isBel p.1 then p.1.real (stepSet N k) else 0) =ᵐ[f]
            fun p => p.1.real (stepSet N k) :=
          hae_bel.mono fun p hp => by simp [hp]
        rw [integral_congr_ae hae, hf.2.2 (stepSet N k) (measurableSet_stepSet N k)]
      have h1 : |∫ p, (belEval φ p.1 - belEval (stepFn φ N) p.1) ∂f| ≤ ε / 2 := by
        calc |∫ p, (belEval φ p.1 - belEval (stepFn φ N) p.1) ∂f|
            ≤ ∫ p, |belEval φ p.1 - belEval (stepFn φ N) p.1| ∂f := abs_integral_le_integral_abs
          _ ≤ ∫ _p, (ε / 2) ∂f := by
              refine integral_mono_ae (h_int_f.sub hstep_int).abs (integrable_const _) ?_
              filter_upwards [hae_bel] with p hp
              haveI := ((isBelief_iff_isBel _).2 hp).1
              have haeθ : ∀ᵐ θ ∂p.1, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hp.2
              have hφp : Integrable φ p.1 := Integrable.of_bound
                φ.continuous.measurable.aestronglyMeasurable ‖φ‖
                (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact φ.norm_coe_le_norm θ)
              have hsp : Integrable (stepFn φ N) p.1 := integrable_stepFn φ N
              simp only [belEval, if_pos hp]
              rw [← integral_sub hφp hsp]
              calc |∫ θ, (φ θ - stepFn φ N θ) ∂p.1|
                  ≤ ∫ θ, |φ θ - stepFn φ N θ| ∂p.1 := abs_integral_le_integral_abs
                _ ≤ ∫ _θ, (ε / 2) ∂p.1 :=
                    integral_mono_ae (hφp.sub hsp).abs (integrable_const _)
                      (haeθ.mono fun θ hθ => by dsimp only; rw [abs_sub_comm]; exact hN_spec θ hθ)
                _ = ε / 2 := by simp
          _ = ε / 2 := by simp
      have h2 : |∫ θ, stepFn φ N θ ∂C.μ0 - ∫ θ, φ θ ∂C.μ0| ≤ ε / 2 := by
        have hsi : Integrable (stepFn φ N) C.μ0 := integrable_stepFn φ N
        rw [← integral_sub hsi h_int_0]
        calc |∫ θ, (stepFn φ N θ - φ θ) ∂C.μ0|
            ≤ ∫ θ, |stepFn φ N θ - φ θ| ∂C.μ0 := abs_integral_le_integral_abs
          _ ≤ ∫ _θ, (ε / 2) ∂C.μ0 :=
              integral_mono_ae (hsi.sub h_int_0).abs (integrable_const _)
                (hae0.mono fun θ hθ => hN_spec θ hθ)
          _ = ε / 2 := by simp
      have hsplit : ∫ p, belEval φ p.1 ∂f - ∫ θ, φ θ ∂C.μ0 =
          (∫ p, (belEval φ p.1 - belEval (stepFn φ N) p.1) ∂f) +
          (∫ θ, stepFn φ N θ ∂C.μ0 - ∫ θ, φ θ ∂C.μ0) := by
        rw [integral_sub h_int_f hstep_int, hstep_eq]; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (by linarith)
    have hzero : |∫ p, belEval φ p.1 ∂f - ∫ θ, φ θ ∂C.μ0| = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h_eps ε hε) (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 hzero)
  have hg_mean : ∫ p, p.1 ∂g = ∫ θ, θ ∂C.μ0 := by
    dsimp only [g, meanProj]
    rw [integral_map h_aem_proj continuous_fst.measurable.aestronglyMeasurable]
    have hae1 : (fun p : Measure ℝ × ℝ => meanOf p.1) =ᵐ[f] fun p => belEval clamp01BCF p.1 :=
      hae_bel.mono fun p hp => by simp [belEval, hp, clamp01BCF, meanOf_eq_integral_clamp01 hp]
    rw [integral_congr_ae hae1, h_bary_bcf clamp01BCF]
    refine integral_congr_ae ((ae_iff.2 hμ0s).mono fun θ hθ => ?_)
    exact clamp01_eq_of_mem hθ
  have hg_mps : C.MPS g := by
    intro m hm
    let g₁ : Measure ℝ := g.map Prod.fst
    haveI : IsProbabilityMeasure g₁ := Measure.isProbabilityMeasure_map continuous_fst.aemeasurable
    have hg₁_supp : g₁ (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.map_apply continuous_fst.measurable measurableSet_Icc.compl]
      refine measure_mono_null (fun p hp => fun h => hp h.1) hg_dm
    have h_g_eq_g₁ : ∀ x : ℝ, g.real (Icc (0 : ℝ) x ×ˢ univ) = g₁.real (Icc (0 : ℝ) x) := by
      intro x
      rw [measureReal_def, measureReal_def, Measure.map_apply continuous_fst.measurable measurableSet_Icc]
      exact congrArg (fun S => (g S).toReal) (by ext p; simp [mem_prod, mem_Icc])
    have h_id_μ0 : ∫ x in (0 : ℝ)..m, C.μ0.real (Icc 0 x) = ∫ θ, max (m - θ) 0 ∂C.μ0 :=
      mps_identity hμ0s hm
    have h_id_g₁ : ∫ x in (0 : ℝ)..m, g₁.real (Icc 0 x) = ∫ θ, max (m - θ) 0 ∂g₁ :=
      mps_identity hg₁_supp hm
    have h_int_swap : ∫ x in (0 : ℝ)..m, (C.μ0.real (Icc 0 x) - g.real (Icc 0 x ×ˢ univ)) =
        ∫ θ, max (m - θ) 0 ∂C.μ0 - ∫ θ, max (m - θ) 0 ∂g₁ := by
      have hint1 : IntervalIntegrable (fun x => C.μ0.real (Icc 0 x)) volume 0 m :=
        Monotone.intervalIntegrable fun a b hab =>
          measureReal_mono (Icc_subset_Icc_right hab) (measure_ne_top _ _)
      have hint2 : IntervalIntegrable (fun x => g.real (Icc 0 x ×ˢ univ)) volume 0 m :=
        Monotone.intervalIntegrable fun a b hab =>
          measureReal_mono (Set.prod_mono (Icc_subset_Icc_right hab) Subset.rfl) (measure_ne_top _ _)
      rw [intervalIntegral.integral_sub hint1 hint2, h_id_μ0]
      congr 1
      have heq_fn : (fun x => g.real (Icc 0 x ×ˢ univ)) = fun x => g₁.real (Icc 0 x) :=
        funext h_g_eq_g₁
      rw [heq_fn, h_id_g₁]
    have h_exp_p : ∫ p : Measure ℝ × ℝ, belEval (mpsTestBCF m) p.1 ∂f = ∫ θ, max (m - θ) 0 ∂C.μ0 := by
      rw [h_bary_bcf (mpsTestBCF m)]
      refine integral_congr_ae ((ae_iff.2 hμ0s).mono fun θ hθ => ?_)
      simp [mpsTestBCF, clamp01_eq_of_mem hθ]
    have h_g₁_int : ∫ θ, max (m - θ) 0 ∂g₁ = ∫ p : Measure ℝ × ℝ, max (m - meanOf p.1) 0 ∂f := by
      have hmeas_mps : AEStronglyMeasurable (fun θ : ℝ => max (m - θ) 0) g₁ :=
        ((continuous_const.sub continuous_id).max continuous_const).measurable.aestronglyMeasurable
      have hmeas_mps2 : AEStronglyMeasurable (fun p : ℝ × ℝ => max (m - p.1) 0) g :=
        ((continuous_const.sub continuous_fst).max continuous_const).measurable.aestronglyMeasurable
      change ∫ θ, max (m - θ) 0 ∂(g.map Prod.fst) = _
      rw [integral_map continuous_fst.aemeasurable hmeas_mps]
      dsimp only [g, meanProj]
      rw [integral_map h_aem_proj hmeas_mps2]
    have h_jensen_pw : ∀ᵐ p : Measure ℝ × ℝ ∂f,
        max (m - meanOf p.1) 0 ≤ belEval (mpsTestBCF m) p.1 := by
      filter_upwards [hae_bel] with p hp
      haveI := ((isBelief_iff_isBel _).2 hp).1
      have haeθ : ∀ᵐ θ ∂p.1, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hp.2
      simp only [belEval, if_pos hp]
      have h_eq_mps : ∫ θ, (mpsTestBCF m) θ ∂p.1 = ∫ θ, max (m - θ) 0 ∂p.1 := by
        refine integral_congr_ae (haeθ.mono fun θ hθ => ?_)
        simp [mpsTestBCF, clamp01_eq_of_mem hθ]
      rw [h_eq_mps]
      have hcvx : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun θ => max (m - θ) 0) :=
        ((convexOn_const m (convex_Icc 0 1)).sub (convexOn_id (convex_Icc 0 1))).sup
          (convexOn_const 0 (convex_Icc 0 1))
      have hint_θ : Integrable (fun θ : ℝ => θ) p.1 := by
        refine Integrable.of_bound continuous_id.measurable.aestronglyMeasurable 1
          (haeθ.mono fun θ hθ => by rw [Real.norm_of_nonneg hθ.1]; exact hθ.2)
      have hint_max : Integrable (fun θ : ℝ => max (m - θ) 0) p.1 := by
        refine Integrable.of_bound
          ((continuous_const.sub continuous_id).max continuous_const).measurable.aestronglyMeasurable
          (|m| + 1) (haeθ.mono fun θ hθ => by
            rw [Real.norm_of_nonneg (le_max_right _ _)]
            refine max_le ?_ (by positivity)
            linarith [le_abs_self m, hθ.1])
      exact convexOn_Icc_integral_le hcvx haeθ hint_θ hint_max
    have hmean_asm : AEStronglyMeasurable (fun p : Measure ℝ × ℝ => meanOf p.1) f :=
      (continuous_fst.measurable.comp_aemeasurable h_aem_proj).aestronglyMeasurable
    have h_int_lhs : Integrable (fun p : Measure ℝ × ℝ => max (m - meanOf p.1) 0) f := by
      have hm_l : AEStronglyMeasurable (fun p : Measure ℝ × ℝ => max (m - meanOf p.1) 0) f :=
        ((continuous_const.sub continuous_id).max continuous_const).measurable.comp_aemeasurable
          hmean_asm.aemeasurable |>.aestronglyMeasurable
      refine Integrable.of_bound hm_l (|m| + 1) ?_
      filter_upwards [hae_bel] with p hp
      have hm_i := meanOf_mem_Icc hp
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self m, hm_i.1]) (by positivity)
    have h_int_rhs : Integrable (fun p : Measure ℝ × ℝ => belEval (mpsTestBCF m) p.1) f :=
      Integrable.of_bound ((measurable_belEval (mpsTestBCF m).continuous).comp measurable_fst).aestronglyMeasurable
        ‖mpsTestBCF m‖ (Eventually.of_forall fun _ => belEval_bound)
    have h_le : ∫ p : Measure ℝ × ℝ, max (m - meanOf p.1) 0 ∂f ≤ ∫ θ, max (m - θ) 0 ∂C.μ0 := by
      calc ∫ p : Measure ℝ × ℝ, max (m - meanOf p.1) 0 ∂f
          ≤ ∫ p : Measure ℝ × ℝ, belEval (mpsTestBCF m) p.1 ∂f := integral_mono_ae h_int_lhs h_int_rhs h_jensen_pw
        _ = ∫ θ, max (m - θ) 0 ∂C.μ0 := h_exp_p
    dsimp [ContModel.mpsSlack]
    rw [h_int_swap, h_g₁_int]
    linarith
  exact ⟨⟨hg_prob, hg_dm, hg_mean⟩, hg_mps⟩


/-! ## Section 2: Finite-Support 1D Strassen's Theorem via Hahn-Banach -/

private lemma convexOn_Icc_discrete_le {K L : ℕ}
    (y : Fin K → ℝ) (z : Fin L → ℝ)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) (hz : ∀ j, z j ∈ Icc (0 : ℝ) 1)
    (a : Fin K → ℝ) (b : Fin L → ℝ)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ j, b j = 1)
    (hmean : ∑ i, a i * y i = ∑ j, b j * z j)
    (hcvx : ∀ c ∈ Icc (0 : ℝ) 1, ∑ i, a i * max (c - y i) 0 ≤ ∑ j, b j * max (c - z j) 0)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc (0 : ℝ) 1) φ) :
    ∑ i, a i * φ (y i) ≤ ∑ j, b j * φ (z j) := by
  let pts : Finset ℝ := {0, 1} ∪ Finset.image y Finset.univ ∪ Finset.image z Finset.univ
  have h0_mem : (0 : ℝ) ∈ pts := by simp [pts]
  have h1_mem : (1 : ℝ) ∈ pts := by simp [pts]
  have hpts_Icc : ∀ x ∈ pts, x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hy i
    · exact hz j
  let Lpts : List ℝ := pts.sort (· ≤ ·)
  have hL_perm : ∀ x, x ∈ Lpts ↔ x ∈ pts := fun x => Finset.mem_sort (· ≤ ·)
  have hL_le : Lpts.Pairwise (· ≤ ·) := pts.pairwise_sort (· ≤ ·)
  have hL_nd : Lpts.Nodup := pts.sort_nodup (· ≤ ·)
  have hL_get_lt : ∀ i j (hi : i < Lpts.length) (hj : j < Lpts.length), i < j → Lpts[i] < Lpts[j] := by
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.1 hL_le i j hi hj hij
    have hne : Lpts[i] ≠ Lpts[j] := fun heq => absurd ((hL_nd.getElem_inj_iff).1 heq) hij.ne
    exact lt_of_le_of_ne hle hne
  have h0_L : (0 : ℝ) ∈ Lpts := (hL_perm 0).2 h0_mem
  have h1_L : (1 : ℝ) ∈ Lpts := (hL_perm 1).2 h1_mem
  have hL_len : 2 ≤ Lpts.length := by
    by_contra hlt
    have hle1 : Lpts.length ≤ 1 := Nat.lt_succ_iff.1 (not_le.1 hlt)
    cases hL : Lpts with
    | nil => simp [hL] at h0_L
    | cons x₀ tl =>
      cases htl : tl with
      | nil =>
        simp only [hL, htl, List.mem_singleton] at h0_L h1_L
        exact absurd (h0_L.trans h1_L.symm) zero_ne_one
      | cons x₁ tl' => simp [hL, htl] at hle1
  let n : ℕ := Lpts.length - 1
  have hn_pos : 1 ≤ n := by omega
  let t : ℕ → ℝ := fun r => Lpts.getD r 1
  have ht_lt : ∀ r, r + 1 ≤ n → t r < t (r + 1) := by
    intro r hr
    have hr1 : r < Lpts.length := by omega
    have hr2 : r + 1 < Lpts.length := by omega
    simp only [t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1,
      List.getElem?_eq_getElem hr2, Option.getD_some]
    exact hL_get_lt r (r + 1) hr1 hr2 (Nat.lt_succ_self r)
  have ht_mono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ n → t r₁ ≤ t r₂ := by
    intro r₁ r₂ h12 h2n
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have h1 : r₁ < Lpts.length := by omega
      have h2 : r₂ < Lpts.length := by omega
      simp only [t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Option.getD_some]
      exact (hL_get_lt r₁ r₂ h1 h2 hlt).le
  have ht_mem : ∀ r ≤ n, t r ∈ Icc (0 : ℝ) 1 := by
    intro r hr
    have hr' : r < Lpts.length := by omega
    have hmem : t r ∈ Lpts := by
      simp only [t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
      exact List.getElem_mem hr'
    exact hpts_Icc _ ((hL_perm _).1 hmem)
  have ht_last : t n = 1 := by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 h1_L
    have hle : t k ≤ t n := ht_mono k n (by omega) le_rfl
    have htk : t k = 1 := by
      simp [t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hkeq]
    exact le_antisymm (ht_mem n le_rfl).2 (htk ▸ hle)
  have ht_find : ∀ x ∈ pts, ∃ r ≤ n, t r = x := by
    intro x hx
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 ((hL_perm x).2 hx)
    refine ⟨k, by omega, ?_⟩
    simp [t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hkeq]
  let s : ℕ → ℝ := fun r => (φ (t (r + 1)) - φ (t r)) / (t (r + 1) - t r)
  have hs_mono : ∀ r, r + 1 < n → s r ≤ s (r + 1) := by
    intro r hr
    exact hφ.slope_mono_adjacent (ht_mem r (by omega)) (ht_mem (r + 2) (by omega))
      (ht_lt r (by omega)) (ht_lt (r + 1) (by omega))
  let ψ : ℝ → ℝ := fun x =>
    φ 1 + s (n - 1) * (x - 1) + ∑ r ∈ Finset.Ico 1 n, (s r - s (r - 1)) * max (t r - x) 0
  have hψ_eq : ∀ k ≤ n, ψ (t (n - k)) = φ (t (n - k)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.sub_zero, ψ, ht_last, sub_self, mul_zero, add_zero]
      have hsum0 : ∑ r ∈ Finset.Ico 1 n, (s r - s (r - 1)) * max (t r - 1) 0 = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_le : r ≤ n := (Finset.mem_Ico.1 hr).2.le
        rw [max_eq_right (sub_nonpos.2 (ht_mem r hr_le).2), mul_zero]
      rw [hsum0, add_zero]
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      let j := n - (k + 1)
      have hj1 : j + 1 = n - k := by omega
      have hjn : j + 1 ≤ n := by omega
      have ih' : ψ (t (j + 1)) = φ (t (j + 1)) := by simpa [hj1] using ih hk'
      have hdiff_sum : ψ (t (j + 1)) - ψ (t j) =
          s (n - 1) * (t (j + 1) - t j) -
            (t (j + 1) - t j) * ∑ r ∈ Finset.Ico (j + 1) n, (s r - s (r - 1)) := by
        dsimp only [ψ]
        have hlin : (φ 1 + s (n - 1) * (t (j + 1) - 1)) - (φ 1 + s (n - 1) * (t j - 1)) =
            s (n - 1) * (t (j + 1) - t j) := by ring
        have hsub : (∑ r ∈ Finset.Ico 1 n, (s r - s (r - 1)) * max (t r - t (j + 1)) 0) -
            (∑ r ∈ Finset.Ico 1 n, (s r - s (r - 1)) * max (t r - t j) 0) =
            -(t (j + 1) - t j) * ∑ r ∈ Finset.Ico (j + 1) n, (s r - s (r - 1)) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          have hsub_ico : Finset.Ico 1 n = Finset.Ico 1 (j + 1) ∪ Finset.Ico (j + 1) n := by
            ext r; simp only [Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.Ico 1 (j + 1)) (Finset.Ico (j + 1) n) := by
            rw [Finset.disjoint_left]; intro r hr1 hr2
            simp only [Finset.mem_Ico] at hr1 hr2; omega
          rw [hsub_ico, Finset.sum_union hdisj]
          have hzero1 : ∑ r ∈ Finset.Ico 1 (j + 1),
              ((s r - s (r - 1)) * max (t r - t (j + 1)) 0 -
                (s r - s (r - 1)) * max (t r - t j) 0) = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hr_le : r ≤ j := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hr).2
            rw [max_eq_right (sub_nonpos.2 (ht_mono r (j + 1) (hr_le.trans (Nat.le_succ j)) hjn)),
                max_eq_right (sub_nonpos.2 (ht_mono r j hr_le (by omega)))]
            ring
          rw [hzero1, zero_add]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_ge : j + 1 ≤ r := (Finset.mem_Ico.1 hr).1
          have hr_le : r ≤ n := (Finset.mem_Ico.1 hr).2.le
          rw [max_eq_left (sub_nonneg.2 (ht_mono (j + 1) r hr_ge hr_le)),
              max_eq_left (sub_nonneg.2 (ht_mono j r ((Nat.le_succ j).trans hr_ge) hr_le))]
          ring
        linarith
      have hteles : ∑ r ∈ Finset.Ico (j + 1) n, (s r - s (r - 1)) = s (n - 1) - s j := by
        clear hdiff_sum ih' ih
        have hsub : ∀ m ≥ j + 1, ∑ r ∈ Finset.Ico (j + 1) m, (s r - s (r - 1)) = s (m - 1) - s j := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ m hm ihm =>
            rw [Finset.sum_Ico_succ_top hm, ihm]
            have hm_eq : m + 1 - 1 = m := by omega
            rw [hm_eq]
            ring
        exact hsub n hjn
      have hsj : s j * (t (j + 1) - t j) = φ (t (j + 1)) - φ (t j) := by
        dsimp [s]
        have hpos : t (j + 1) - t j ≠ 0 := sub_ne_zero.2 (ht_lt j hjn).ne'
        field_simp [hpos]
      have hdiff_eq : ψ (t (j + 1)) - ψ (t j) = φ (t (j + 1)) - φ (t j) := by
        rw [hdiff_sum, hteles]
        calc s (n - 1) * (t (j + 1) - t j) - (t (j + 1) - t j) * (s (n - 1) - s j)
            = s j * (t (j + 1) - t j) := by ring
          _ = φ (t (j + 1)) - φ (t j) := hsj
      change ψ (t j) = φ (t j)
      linarith
  have hψ_y : ∀ i, φ (y i) = ψ (y i) := fun i => by
    have hy_pts : y i ∈ pts := by simp [pts]
    obtain ⟨r, hr, hr_eq⟩ := ht_find (y i) hy_pts
    have heq : n - (n - r) = r := by omega
    rw [← hr_eq, ← heq]
    exact (hψ_eq (n - r) (by omega)).symm
  have hψ_z : ∀ j, φ (z j) = ψ (z j) := fun j => by
    have hz_pts : z j ∈ pts := by simp [pts]
    obtain ⟨r, hr, hr_eq⟩ := ht_find (z j) hz_pts
    have heq : n - (n - r) = r := by omega
    rw [← hr_eq, ← heq]
    exact (hψ_eq (n - r) (by omega)).symm
  have h_diff : ∑ i, a i * φ (y i) - ∑ j, b j * φ (z j) =
      ∑ r ∈ Finset.Ico 1 n, (s r - s (r - 1)) *
        (∑ i, a i * max (t r - y i) 0 - ∑ j, b j * max (t r - z j) 0) := by
    simp_rw [hψ_y, hψ_z]
    dsimp only [ψ]
    have hsplit_a : ∑ i, a i * (φ 1 + s (n - 1) * (y i - 1) +
        ∑ r ∈ Finset.Ico 1 n, (s r - s (r - 1)) * max (t r - y i) 0) =
        (∑ i, a i * (φ 1 + s (n - 1) * (y i - 1))) +
        ∑ i, ∑ r ∈ Finset.Ico 1 n, a i * ((s r - s (r - 1)) * max (t r - y i) 0) := by
      simp_rw [mul_add (a _), Finset.sum_add_distrib, Finset.mul_sum]
    have hsplit_b : ∑ j, b j * (φ 1 + s (n - 1) * (z j - 1) +
        ∑ r ∈ Finset.Ico 1 n, (s r - s (r - 1)) * max (t r - z j) 0) =
        (∑ j, b j * (φ 1 + s (n - 1) * (z j - 1))) +
        ∑ j, ∑ r ∈ Finset.Ico 1 n, b j * ((s r - s (r - 1)) * max (t r - z j) 0) := by
      simp_rw [mul_add (b _), Finset.sum_add_distrib, Finset.mul_sum]
    have hsum_c : ∑ i, a i * (φ 1 + s (n - 1) * (y i - 1)) =
        ∑ j, b j * (φ 1 + s (n - 1) * (z j - 1)) := by
      have ha_sub : ∑ i, a i * (φ 1 + s (n - 1) * (y i - 1)) =
          (φ 1 - s (n - 1)) * (∑ i, a i) + s (n - 1) * (∑ i, a i * y i) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hb_sub : ∑ j, b j * (φ 1 + s (n - 1) * (z j - 1)) =
          (φ 1 - s (n - 1)) * (∑ j, b j) + s (n - 1) * (∑ j, b j * z j) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [ha_sub, hb_sub, ha1, hb1, hmean]
    have hsum_swap_a : ∑ i, ∑ r ∈ Finset.Ico 1 n, a i * ((s r - s (r - 1)) * max (t r - y i) 0) =
        ∑ r ∈ Finset.Ico 1 n, (s r - s (r - 1)) * ∑ i, a i * max (t r - y i) 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum_swap_b : ∑ j, ∑ r ∈ Finset.Ico 1 n, b j * ((s r - s (r - 1)) * max (t r - z j) 0) =
        ∑ r ∈ Finset.Ico 1 n, (s r - s (r - 1)) * ∑ j, b j * max (t r - z j) 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit_a, hsplit_b, hsum_c, hsum_swap_a, hsum_swap_b]
    have hcancel : ∀ X Y Z : ℝ, (X + Y) - (X + Z) = Y - Z := fun _ _ _ => by ring
    rw [hcancel, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hle0 : ∑ i, a i * φ (y i) - ∑ j, b j * φ (z j) ≤ 0 := by
    rw [h_diff]
    refine Finset.sum_nonpos fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.1 hr).1
    have hrn : r < n := (Finset.mem_Ico.1 hr).2
    have hslope : 0 ≤ s r - s (r - 1) := by
      have := hs_mono (r - 1) (by omega)
      have heq : r - 1 + 1 = r := by omega
      rw [heq] at this; linarith
    have hcvx_r : ∑ i, a i * max (t r - y i) 0 - ∑ j, b j * max (t r - z j) 0 ≤ 0 :=
      sub_nonpos.2 (hcvx (t r) (ht_mem r hrn.le))
    exact mul_nonpos_of_nonneg_of_nonpos hslope hcvx_r
  linarith

private lemma discrete_strassen {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (y : Fin K → ℝ) (z : Fin L → ℝ)
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) (hz : ∀ j, z j ∈ Icc (0 : ℝ) 1)
    (a : Fin K → ℝ) (b : Fin L → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ j, 0 ≤ b j)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ j, b j = 1)
    (hmean : ∑ i, a i * y i = ∑ j, b j * z j)
    (hcvx : ∀ c ∈ Icc (0 : ℝ) 1, ∑ i, a i * max (c - y i) 0 ≤ ∑ j, b j * max (c - z j) 0) :
    ∃ w : Fin K → Fin L → ℝ,
      (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = a i) ∧
      (∀ j, ∑ i, w i j = b j) ∧
      (∀ i, ∑ j, w i j * z j = a i * y i) := by
  let E := (Fin K → ℝ) × (Fin L → ℝ) × (Fin K → ℝ)
  let W : Set (Fin K × Fin L → ℝ) := {w | (∀ p, 0 ≤ w p) ∧ ∑ p, w p = 1}
  have hW_conv : Convex ℝ W := by
    intro w₁ hw₁ w₂ hw₂ t₁ t₂ ht₁ ht₂ hsum
    refine ⟨fun p => add_nonneg (mul_nonneg ht₁ (hw₁.1 p)) (mul_nonneg ht₂ (hw₂.1 p)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁.2, hw₂.2, mul_one]
    exact hsum
  have hW_closed : IsClosed W := by
    have h1 : IsClosed {w : Fin K × Fin L → ℝ | ∀ p, 0 ≤ w p} := by
      have heq : {w : Fin K × Fin L → ℝ | ∀ p, 0 ≤ w p} = ⋂ p, {w : Fin K × Fin L → ℝ | 0 ≤ w p} := by
        ext; simp
      rw [heq]
      exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed {w : Fin K × Fin L → ℝ | ∑ p, w p = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun p _ => continuous_apply p) continuous_const
    exact h1.inter h2
  have hW_bdd : Bornology.IsBounded W := by
    refine isBounded_iff_forall_norm_le.2 ⟨1, fun w hw => ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro p
    rw [Real.norm_of_nonneg (hw.1 p)]
    calc w p ≤ ∑ q, w q := Finset.single_le_sum (fun q _ => hw.1 q) (Finset.mem_univ p)
      _ = 1 := hw.2
  have hW_comp : IsCompact W := Metric.isCompact_of_isClosed_isBounded hW_closed hW_bdd
  let T : (Fin K × Fin L → ℝ) →ₗ[ℝ] E :=
    { toFun := fun w =>
        (fun i => ∑ j, w (i, j), fun j => ∑ i, w (i, j), fun i => ∑ j, w (i, j) * z j)
      map_add' := fun w₁ w₂ => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun i => ?_))
        · change ∑ j, (w₁ (i, j) + w₂ (i, j)) = (∑ j, w₁ (i, j)) + ∑ j, w₂ (i, j)
          exact Finset.sum_add_distrib
        · change ∑ i, (w₁ (i, j) + w₂ (i, j)) = (∑ i, w₁ (i, j)) + ∑ i, w₂ (i, j)
          exact Finset.sum_add_distrib
        · change ∑ j, (w₁ (i, j) + w₂ (i, j)) * z j = (∑ j, w₁ (i, j) * z j) + ∑ j, w₂ (i, j) * z j
          simp_rw [add_mul]; exact Finset.sum_add_distrib
      map_smul' := fun r w => by
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun i => ?_))
        · change ∑ j, r * w (i, j) = r * ∑ j, w (i, j)
          exact (Finset.mul_sum _ _ _).symm
        · change ∑ i, r * w (i, j) = r * ∑ i, w (i, j)
          exact (Finset.mul_sum _ _ _).symm
        · change ∑ j, (r * w (i, j)) * z j = r * ∑ j, w (i, j) * z j
          simp_rw [mul_assoc]; exact (Finset.mul_sum _ _ _).symm }
  let S : Set E := T '' W
  have hS_conv : Convex ℝ S := hW_conv.linear_image T
  have hS_comp : IsCompact S := hW_comp.image T.continuous_of_finiteDimensional
  let target : E := (a, b, fun i => a i * y i)
  by_cases hmem : target ∈ S
  · rcases hmem with ⟨w, hwW, hw_eq⟩
    refine ⟨fun i j => w (i, j), fun i j => hwW.1 (i, j), ?_, ?_, ?_⟩
    · intro i; exact congrFun (congrArg Prod.fst hw_eq) i
    · intro j; exact congrFun (congrArg (fun x : E => x.2.1) hw_eq) j
    · intro i; exact congrFun (congrArg (fun x : E => x.2.2) hw_eq) i
  · exfalso
    obtain ⟨F, c, hFS, hcF⟩ := geometric_hahn_banach_closed_point hS_conv hS_comp.isClosed hmem
    let u : Fin K → ℝ := fun i => F (Pi.single i 1, 0, 0)
    let v : Fin L → ℝ := fun j => F (0, Pi.single j 1, 0)
    let lam : Fin K → ℝ := fun i => F (0, 0, Pi.single i 1)
    have hF_eval : ∀ x : E, F x = ∑ i, u i * x.1 i + ∑ j, v j * x.2.1 j + ∑ i, lam i * x.2.2 i := by
      intro x
      have hx_eq : x = (∑ i, x.1 i • (Pi.single i 1, (0 : Fin L → ℝ), (0 : Fin K → ℝ))) +
          (∑ j, x.2.1 j • ((0 : Fin K → ℝ), Pi.single j 1, (0 : Fin K → ℝ))) +
          (∑ i, x.2.2 i • ((0 : Fin K → ℝ), (0 : Fin L → ℝ), Pi.single i 1)) := by
        have hp1 : ∀ (s : Finset (Fin K)) (g : Fin K → Fin K → ℝ),
            (∑ i ∈ s, ((g i, (0 : Fin L → ℝ), (0 : Fin K → ℝ)) : E)) = (∑ i ∈ s, g i, 0, 0) := by
          intro s g; induction s using Finset.induction_on with
          | empty => rfl
          | @insert i s hi ih => simp [hi, ih, Prod.mk_add_mk]
        have hp2 : ∀ (s : Finset (Fin L)) (g : Fin L → Fin L → ℝ),
            (∑ j ∈ s, (((0 : Fin K → ℝ), g j, (0 : Fin K → ℝ)) : E)) = (0, ∑ j ∈ s, g j, 0) := by
          intro s g; induction s using Finset.induction_on with
          | empty => rfl
          | @insert j s hj ih => simp [hj, ih, Prod.mk_add_mk]
        have hp3 : ∀ (s : Finset (Fin K)) (g : Fin K → Fin K → ℝ),
            (∑ i ∈ s, (((0 : Fin K → ℝ), (0 : Fin L → ℝ), g i) : E)) = (0, 0, ∑ i ∈ s, g i) := by
          intro s g; induction s using Finset.induction_on with
          | empty => rfl
          | @insert i s hi ih => simp [hi, ih, Prod.mk_add_mk]
        have he1 : (∑ i, x.1 i • Pi.single i (1 : ℝ)) = x.1 := by
          ext i; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_boole]
        have he2 : (∑ j, x.2.1 j • Pi.single j (1 : ℝ)) = x.2.1 := by
          ext j; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_boole]
        have he3 : (∑ i, x.2.2 i • Pi.single i (1 : ℝ)) = x.2.2 := by
          ext i; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_boole]
        simp_rw [Prod.smul_mk, smul_zero]
        rw [hp1, hp2, hp3, he1, he2, he3]
        dsimp only [E]
        simp only [Prod.mk_add_mk, add_zero, zero_add]
        exact Prod.ext rfl (Prod.ext rfl rfl)
      conv_lhs => rw [hx_eq]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, u, v, lam]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h_atom : ∀ i j, u i + v j + lam i * z j < c := by
      intro i j
      let e : Fin K × Fin L → ℝ := Pi.single (i, j) 1
      have heW : e ∈ W := by
        refine ⟨fun p => ?_, ?_⟩
        · simp [e, Pi.single_apply]; split_ifs <;> norm_num
        · simp [e]
      have hTe := hFS (T e) ⟨e, heW, rfl⟩
      rw [hF_eval] at hTe
      have h1 : ∀ i', (T e).1 i' = if i' = i then 1 else 0 := fun i' => by
        dsimp [T, e]
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_apply, Prod.ext_iff, eq_comm]
        · intro j' _ hj'; simp [Pi.single_apply, Prod.ext_iff, hj']
        · simp
      have h2 : ∀ j', (T e).2.1 j' = if j' = j then 1 else 0 := fun j' => by
        dsimp [T, e]
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_apply, Prod.ext_iff, eq_comm]
        · intro i' _ hi'; simp [Pi.single_apply, Prod.ext_iff, hi']
        · simp
      have h3 : ∀ i', (T e).2.2 i' = if i' = i then z j else 0 := fun i' => by
        dsimp [T, e]
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_apply, Prod.ext_iff, eq_comm]
        · intro j' _ hj'; simp [Pi.single_apply, Prod.ext_iff, hj']
        · simp
      simp only [h1, h2, h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hTe
      exact hTe
    let i₀ : Fin K := ⟨0, hK⟩
    let φ : ℝ → ℝ := fun t => Finset.sup' Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ (fun i => u i + lam i * t)
    have hφ_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := by
      refine ⟨convex_Icc 0 1, fun x _ y _ a₁ a₂ ha₁ ha₂ hsum => ?_⟩
      dsimp only [φ]
      refine Finset.sup'_le _ _ fun i _ => ?_
      have hi_x : u i + lam i * x ≤ Finset.sup' Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ (fun i => u i + lam i * x) :=
        Finset.le_sup' (fun i => u i + lam i * x) (Finset.mem_univ i)
      have hi_y : u i + lam i * y ≤ Finset.sup' Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ (fun i => u i + lam i * y) :=
        Finset.le_sup' (fun i => u i + lam i * y) (Finset.mem_univ i)
      have hlin : u i + lam i * (a₁ • x + a₂ • y) =
          a₁ * (u i + lam i * x) + a₂ * (u i + lam i * y) := by
        simp only [smul_eq_mul]
        calc u i + lam i * (a₁ * x + a₂ * y)
            = (a₁ + a₂) * u i + lam i * (a₁ * x + a₂ * y) := by rw [hsum, one_mul]
          _ = a₁ * (u i + lam i * x) + a₂ * (u i + lam i * y) := by ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left hi_x ha₁) (mul_le_mul_of_nonneg_left hi_y ha₂)
    have hu_le : ∀ i, u i + lam i * y i ≤ φ (y i) := fun i => by
      dsimp only [φ]
      exact Finset.le_sup' (fun k => u k + lam k * y i) (Finset.mem_univ i)
    have hv_le : ∀ j, v j ≤ c - φ (z j) := fun j => by
      have hφ_le : φ (z j) ≤ c - v j := by
        dsimp only [φ]
        refine Finset.sup'_le _ _ fun i _ => ?_
        linarith [h_atom i j]
      linarith
    rw [hF_eval] at hcF
    have hupper : ∑ i, u i * a i + ∑ j, v j * b j + ∑ i, lam i * (a i * y i) ≤
        c + (∑ i, a i * φ (y i) - ∑ j, b j * φ (z j)) := by
      have h1 : ∑ i, u i * a i + ∑ i, lam i * (a i * y i) ≤ ∑ i, a i * φ (y i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        calc u i * a i + lam i * (a i * y i) = a i * (u i + lam i * y i) := by ring
          _ ≤ a i * φ (y i) := mul_le_mul_of_nonneg_left (hu_le i) (ha0 i)
      have h2 : ∑ j, v j * b j ≤ c - ∑ j, b j * φ (z j) := by
        calc ∑ j, v j * b j ≤ ∑ j, b j * (c - φ (z j)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [mul_comm (v j) (b j)]
              exact mul_le_mul_of_nonneg_left (hv_le j) (hb0 j)
          _ = c * (∑ j, b j) - ∑ j, b j * φ (z j) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
              ring
          _ = c - ∑ j, b j * φ (z j) := by rw [hb1, mul_one]
      linarith
    have hstrict : ∑ j, b j * φ (z j) < ∑ i, a i * φ (y i) := by
      dsimp only [target] at hcF
      linarith
    have hle := convexOn_Icc_discrete_le y z hy hz a b ha1 hb1 hmean hcvx hφ_conv
    linarith


/-! ## Section 3: Continuous 1D Strassen's Theorem via Dyadic Approximation + Prokhorov -/

private noncomputable def dyadicCell (N : ℕ) (k : ℕ) : Set ℝ :=
  if k + 1 = N then Icc ((k : ℝ) / (N : ℝ)) 1
  else Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))

private lemma measurableSet_dyadicCell (N k : ℕ) : MeasurableSet (dyadicCell N k) := by
  by_cases hk : k + 1 = N <;> simp [dyadicCell, hk, measurableSet_Icc, measurableSet_Ico]

private lemma dyadicCell_subset_Icc {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) :
    dyadicCell N k ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  by_cases htop : k + 1 = N
  · simp only [dyadicCell, if_pos htop, mem_Icc] at hx
    exact ⟨(div_nonneg (Nat.cast_nonneg k) hNpos.le).trans hx.1, hx.2⟩
  · simp only [dyadicCell, if_neg htop, mem_Ico] at hx
    refine ⟨(div_nonneg (Nat.cast_nonneg k) hNpos.le).trans hx.1, ?_⟩
    have h1 : ((k : ℝ) + 1) / (N : ℝ) ≤ 1 :=
      (div_le_one hNpos).2 (by exact_mod_cast Nat.succ_le_of_lt hk)
    exact hx.2.le.trans h1

private lemma dyadicCell_le_bounds {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) {x : ℝ}
    (hx : x ∈ dyadicCell N k) :
    (k : ℝ) / (N : ℝ) ≤ x ∧ x ≤ ((k : ℝ) + 1) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  by_cases htop : k + 1 = N
  · simp only [dyadicCell, if_pos htop, mem_Icc] at hx
    have h1 : ((k : ℝ) + 1) / (N : ℝ) = 1 := by
      have : (k : ℝ) + 1 = (N : ℝ) := by exact_mod_cast htop
      rw [this, div_self hNpos.ne']
    exact ⟨hx.1, h1.symm ▸ hx.2⟩
  · simp only [dyadicCell, if_neg htop, mem_Ico] at hx
    exact ⟨hx.1, hx.2.le⟩

private lemma dyadicCell_unique {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃! k : Fin N, x ∈ dyadicCell N k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  by_cases hx1 : x = 1
  · subst hx1
    refine ⟨⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩, ?_, ?_⟩
    · have htop : N - 1 + 1 = N := Nat.sub_add_cancel hN
      simp only [dyadicCell, if_pos htop, mem_Icc]
      refine ⟨(div_le_one hNpos).2 (by exact_mod_cast Nat.sub_le N 1), le_rfl⟩
    · intro k hk
      by_contra hne
      have hk_lt := k.isLt
      have htop : (k : ℕ) + 1 ≠ N := fun h => hne (Fin.ext (by simp; omega))
      simp only [dyadicCell, if_neg htop, mem_Ico] at hk
      have hle : ((k : ℝ) + 1) / (N : ℝ) ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast k.isLt)
      linarith [hk.2]
  · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    let m : ℕ := Nat.floor (x * (N : ℝ))
    have hm_lt : m < N := by
      have hprod : x * (N : ℝ) < (N : ℝ) := by nlinarith [hx_lt, hNpos]
      exact (Nat.floor_lt (mul_nonneg hx.1 hNpos.le)).2 hprod
    have hm_mem : x ∈ dyadicCell N m := by
      have hlo : (m : ℝ) ≤ x * (N : ℝ) := Nat.floor_le (mul_nonneg hx.1 hNpos.le)
      have hhi : x * (N : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      by_cases htop : m + 1 = N
      · simp only [dyadicCell, if_pos htop, mem_Icc]
        exact ⟨(div_le_iff₀ hNpos).2 hlo, hx.2⟩
      · simp only [dyadicCell, if_neg htop, mem_Ico]
        exact ⟨(div_le_iff₀ hNpos).2 hlo, (lt_div_iff₀ hNpos).2 hhi⟩
    refine ⟨⟨m, hm_lt⟩, hm_mem, fun k hk => ?_⟩
    have hkb := dyadicCell_le_bounds hN k.isLt hk
    have hmb := dyadicCell_le_bounds hN hm_lt hm_mem
    have hlt1 : (k : ℝ) < (m : ℝ) + 1 := by
      have : x * (N : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have : (k : ℝ) ≤ x * (N : ℝ) := (div_le_iff₀ hNpos).1 hkb.1
      linarith
    have hlt2 : (m : ℝ) < (k : ℝ) + 1 := by
      have hlo : (m : ℝ) ≤ x * (N : ℝ) := Nat.floor_le (mul_nonneg hx.1 hNpos.le)
      by_cases htop : (k : ℕ) + 1 = N
      · have h1 : ((k : ℝ) + 1) / (N : ℝ) = 1 := by
          have : ((k : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast htop
          rw [this, div_self hNpos.ne']
        have : x < ((k : ℝ) + 1) / (N : ℝ) := h1.symm ▸ hx_lt
        have : x * (N : ℝ) < (k : ℝ) + 1 := (lt_div_iff₀ hNpos).1 this
        linarith
      · simp only [dyadicCell, if_neg htop, mem_Ico] at hk
        have : x * (N : ℝ) < (k : ℝ) + 1 := (lt_div_iff₀ hNpos).1 hk.2
        linarith
    have hkm : (k : ℕ) < m + 1 := by exact_mod_cast hlt1
    have hmk : m < (k : ℕ) + 1 := by exact_mod_cast hlt2
    have hk_eq : (k : ℕ) = m := by omega
    exact Fin.ext hk_eq

private lemma strassen_1d (g₁ μ0 : Measure ℝ)
    [IsProbabilityMeasure g₁] [IsProbabilityMeasure μ0]
    (hg₁ : g₁ (Icc 0 1)ᶜ = 0) (hμ0 : μ0 (Icc 0 1)ᶜ = 0)
    (hmean : ∫ m, m ∂g₁ = ∫ θ, θ ∂μ0)
    (hmps : ∀ c ∈ Icc (0 : ℝ) 1, ∫ m, max (c - m) 0 ∂g₁ ≤ ∫ θ, max (c - θ) 0 ∂μ0) :
    ∃ ρ : Measure (ℝ × ℝ),
      IsProbabilityMeasure ρ ∧ ρ (Icc 0 1 ×ˢ Icc 0 1)ᶜ = 0 ∧
      ρ.fst = g₁ ∧ ρ.snd = μ0 ∧
      ∀ ψ : C(Icc (0 : ℝ) 1, ℝ),
        ∫ p : ℝ × ℝ, (if h : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 then
          (p.2 - p.1) * ψ ⟨p.1, h.1⟩ else 0) ∂ρ = 0 := by
  let E := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1
  haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  haveI : CompactSpace E := inferInstance
  haveI : CompactSpace (ProbabilityMeasure E) := inferInstance
  have hae_g₁ : ∀ᵐ m ∂g₁, m ∈ Icc (0 : ℝ) 1 := ae_iff.2 hg₁
  have hae_μ0 : ∀ᵐ θ ∂μ0, θ ∈ Icc (0 : ℝ) 1 := ae_iff.2 hμ0
  have hint_id_g₁ : Integrable (fun m : ℝ => m) g₁ := by
    refine Integrable.of_bound continuous_id.measurable.aestronglyMeasurable 1
      (hae_g₁.mono fun m hm => by rw [Real.norm_of_nonneg hm.1]; exact hm.2)
  have hint_id_μ0 : Integrable (fun θ : ℝ => θ) μ0 := by
    refine Integrable.of_bound continuous_id.measurable.aestronglyMeasurable 1
      (hae_μ0.mono fun θ hθ => by rw [Real.norm_of_nonneg hθ.1]; exact hθ.2)
  -- For each `N = n + 1`, construct a discrete Strassen coupling `ρ_n` supported on `E`.
  let build_approx : ∀ n : ℕ, ∃ ρn : ProbabilityMeasure E,
      (∀ φ : C(Icc (0 : ℝ) 1, ℝ),
        |∫ p : E, φ p.1 ∂ρn - ∫ m, (if hm : m ∈ Icc (0 : ℝ) 1 then φ ⟨m, hm⟩ else 0) ∂g₁| ≤
          (sSup (Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
            if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0))) ∧
      (∀ φ : C(Icc (0 : ℝ) 1, ℝ),
        |∫ p : E, φ p.2 ∂ρn - ∫ θ, (if hθ : θ ∈ Icc (0 : ℝ) 1 then φ ⟨θ, hθ⟩ else 0) ∂μ0| ≤
          (sSup (Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
            if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0))) ∧
      (∀ ψ : C(Icc (0 : ℝ) 1, ℝ), ∫ p : E, ((p.2 : ℝ) - (p.1 : ℝ)) * ψ p.1 ∂ρn = 0) := by
    intro n
    let N : ℕ := n + 1
    have hN : 0 < N := Nat.succ_pos n
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    let a : Fin N → ℝ := fun i => g₁.real (dyadicCell N i)
    let y : Fin N → ℝ := fun i =>
      if g₁ (dyadicCell N i) = 0 then (i : ℝ) / (N : ℝ)
      else (∫ m in dyadicCell N i, m ∂g₁) / g₁.real (dyadicCell N i)
    have ha0 : ∀ i, 0 ≤ a i := fun _ => measureReal_nonneg
    have ha1 : ∑ i, a i = 1 := by
      let cell : Fin N → Set ℝ := fun i => dyadicCell N i
      have hunion : (⋃ i : Fin N, cell i) = Icc (0 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨_, ⟨i, rfl⟩, hx⟩; exact dyadicCell_subset_Icc hN i.isLt hx
        · intro hx; obtain ⟨i, hi, _⟩ := dyadicCell_unique hN hx; exact mem_iUnion.2 ⟨i, hi⟩
      have hdisj : Pairwise (Function.onFun Disjoint cell) := by
        intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        have hxIcc := dyadicCell_subset_Icc hN i.isLt hxi
        obtain ⟨_, _, huniq⟩ := dyadicCell_unique hN hxIcc
        exact hij ((huniq i hxi).trans (huniq j hxj).symm)
      have hm_cell : ∀ i : Fin N, MeasurableSet (cell i) := fun i => measurableSet_dyadicCell N i
      have hm_sum := MeasureTheory.measure_iUnion (μ := g₁) hdisj hm_cell
      rw [hunion, tsum_fintype] at hm_sum
      have hg1_Icc : g₁ (Icc (0 : ℝ) 1) = 1 := by
        have h := measure_add_measure_compl (μ := g₁) (s := Icc (0 : ℝ) 1) measurableSet_Icc
        rw [hg₁, add_zero, measure_univ] at h
        exact h
      have hsum_enn : ∑ i : Fin N, g₁ (cell i) = 1 := hm_sum.symm.trans hg1_Icc
      calc ∑ i : Fin N, a i
          = ∑ i : Fin N, (g₁ (cell i)).toReal := by simp only [a, cell, measureReal_def]
        _ = (∑ i : Fin N, g₁ (cell i)).toReal :=
            (ENNReal.toReal_sum (fun i _ => measure_ne_top g₁ _)).symm
        _ = 1 := by rw [hsum_enn, ENNReal.toReal_one]
    have hy_bounds : ∀ i : Fin N, y i ∈ dyadicCell N i → True := fun _ _ => trivial
    have hy_cell : ∀ i : Fin N,
        (i : ℝ) / (N : ℝ) ≤ y i ∧ y i ≤ ((i : ℝ) + 1) / (N : ℝ) := by
      intro i
      dsimp only [y]
      by_cases hi0 : g₁ (dyadicCell N i) = 0
      · rw [if_pos hi0]
        exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hNpos.le⟩
      · rw [if_neg hi0]
        have hai_pos : 0 < g₁.real (dyadicCell N i) := by
          rw [measureReal_def]; exact ENNReal.toReal_pos hi0 (measure_ne_top g₁ _)
        have hlo : (i : ℝ) / (N : ℝ) * g₁.real (dyadicCell N i) ≤ ∫ m in dyadicCell N i, m ∂g₁ := by
          calc (i : ℝ) / (N : ℝ) * g₁.real (dyadicCell N i)
              = ∫ _m in dyadicCell N i, ((i : ℝ) / (N : ℝ)) ∂g₁ := by simp [mul_comm]
            _ ≤ ∫ m in dyadicCell N i, m ∂g₁ := by
                refine setIntegral_mono_ae_restrict (integrable_const _) hint_id_g₁.integrableOn ?_
                filter_upwards [ae_restrict_mem (measurableSet_dyadicCell N i)] with m hm
                exact (dyadicCell_le_bounds hN i.isLt hm).1
        have hhi : ∫ m in dyadicCell N i, m ∂g₁ ≤ ((i : ℝ) + 1) / (N : ℝ) * g₁.real (dyadicCell N i) := by
          calc ∫ m in dyadicCell N i, m ∂g₁
              ≤ ∫ _m in dyadicCell N i, (((i : ℝ) + 1) / (N : ℝ)) ∂g₁ := by
                refine setIntegral_mono_ae_restrict hint_id_g₁.integrableOn (integrable_const _) ?_
                filter_upwards [ae_restrict_mem (measurableSet_dyadicCell N i)] with m hm
                exact (dyadicCell_le_bounds hN i.isLt hm).2
            _ = ((i : ℝ) + 1) / (N : ℝ) * g₁.real (dyadicCell N i) := by simp [mul_comm]
        exact ⟨(le_div_iff₀ hai_pos).2 hlo, (div_le_iff₀ hai_pos).2 hhi⟩
    have hy_Icc : ∀ i : Fin N, y i ∈ Icc (0 : ℝ) 1 := fun i =>
      ⟨(div_nonneg (Nat.cast_nonneg i) hNpos.le).trans (hy_cell i).1,
       (hy_cell i).2.trans ((div_le_one hNpos).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt))⟩
    have hy_mean_eq : ∑ i : Fin N, a i * y i = ∫ m, m ∂g₁ := by
      have hterm : ∀ i : Fin N, a i * y i = ∫ m in dyadicCell N i, m ∂g₁ := fun i => by
        dsimp only [a, y]
        by_cases hi0 : g₁ (dyadicCell N i) = 0
        · rw [if_pos hi0, measureReal_def, hi0, ENNReal.toReal_zero, zero_mul,
            Measure.restrict_eq_zero.2 hi0, integral_zero_measure]
        · rw [if_neg hi0]
          have hai_ne : g₁.real (dyadicCell N i) ≠ 0 := by
            rw [measureReal_def]; exact (ENNReal.toReal_pos hi0 (measure_ne_top g₁ _)).ne'
          field_simp [hai_ne]
      simp_rw [hterm]
      let cell : Fin N → Set ℝ := fun i => dyadicCell N i
      have hdisj : Pairwise (Function.onFun Disjoint cell) := by
        intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
        obtain ⟨_, _, hu⟩ := dyadicCell_unique hN (dyadicCell_subset_Icc hN i.isLt hxi)
        exact hij ((hu i hxi).trans (hu j hxj).symm)
      have hunion : (⋃ i : Fin N, cell i) = Icc (0 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨_, ⟨i, rfl⟩, hx⟩; exact dyadicCell_subset_Icc hN i.isLt hx
        · intro hx; obtain ⟨i, hi, _⟩ := dyadicCell_unique hN hx; exact mem_iUnion.2 ⟨i, hi⟩
      have hm_cell : ∀ i : Fin N, MeasurableSet (cell i) := fun i => measurableSet_dyadicCell N i
      change (∑ i : Fin N, ∫ m in cell i, m ∂g₁) = ∫ m, m ∂g₁
      rw [← integral_iUnion_fintype hm_cell hdisj (fun i => hint_id_g₁.integrableOn), hunion]
      have hae_Icc : (Icc (0 : ℝ) 1 : Set ℝ).indicator (fun m => m) =ᵐ[g₁] fun m => m :=
        hae_g₁.mono fun m hm => Set.indicator_of_mem hm _
      rw [← integral_indicator measurableSet_Icc]
      exact integral_congr_ae hae_Icc
    have ha_cvx : ∀ c ∈ Icc (0 : ℝ) 1,
        ∑ i : Fin N, a i * max (c - y i) 0 ≤ ∫ m, max (c - m) 0 ∂g₁ := by
      intro c hc
      have hint_max : Integrable (fun m => max (c - m) 0) g₁ := by
        refine Integrable.of_bound
          ((continuous_const.sub continuous_id).max continuous_const).measurable.aestronglyMeasurable
          (|c| + 1) (hae_g₁.mono fun m hm => by
            rw [Real.norm_of_nonneg (le_max_right _ _)]
            exact max_le (by linarith [le_abs_self c, hm.1]) (by positivity))
      have hterm : ∀ i : Fin N, a i * max (c - y i) 0 ≤ ∫ m in dyadicCell N i, max (c - m) 0 ∂g₁ := by
        intro i
        by_cases hi0 : g₁ (dyadicCell N i) = 0
        · simp only [a, measureReal_def, hi0, ENNReal.toReal_zero, zero_mul,
            Measure.restrict_eq_zero.2 hi0, integral_zero_measure, le_rfl]
        · let Pi : Measure ℝ := (g₁ (dyadicCell N i))⁻¹ • g₁.restrict (dyadicCell N i)
          have hPi_prob : IsProbabilityMeasure Pi :=
            ⟨by rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
              ENNReal.inv_mul_cancel hi0 (measure_ne_top g₁ _)]⟩
          have hPi_mem : ∀ᵐ m ∂Pi, m ∈ Icc (0 : ℝ) 1 := by
            rw [ae_iff]
            change Pi (Icc (0 : ℝ) 1)ᶜ = 0
            have h0 : g₁.restrict (dyadicCell N i) (Icc (0 : ℝ) 1)ᶜ = 0 := by
              rw [Measure.restrict_apply measurableSet_Icc.compl]
              exact measure_mono_null Set.inter_subset_left hg₁
            simp only [Pi, Measure.smul_apply, smul_eq_mul, h0, mul_zero]
          have hPi_int_m : Integrable (fun m : ℝ => m) Pi :=
            hint_id_g₁.integrableOn.smul_measure (ENNReal.inv_ne_top.2 hi0)
          have hPi_int_max : Integrable (fun m : ℝ => max (c - m) 0) Pi :=
            hint_max.integrableOn.smul_measure (ENNReal.inv_ne_top.2 hi0)
          have hcvx_fn : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun m => max (c - m) 0) :=
            ((convexOn_const c (convex_Icc 0 1)).sub (convexOn_id (convex_Icc 0 1))).sup
              (convexOn_const 0 (convex_Icc 0 1))
          have hjen := convexOn_Icc_integral_le hcvx_fn hPi_mem hPi_int_m hPi_int_max
          have hy_Pi : y i = ∫ m, m ∂Pi := by
            simp only [y, if_neg hi0, Pi, integral_smul_measure, smul_eq_mul,
              ENNReal.toReal_inv, ← measureReal_def, div_eq_mul_inv, mul_comm]
          have hmax_Pi : ∫ m, max (c - m) 0 ∂Pi =
              (a i)⁻¹ * ∫ m in dyadicCell N i, max (c - m) 0 ∂g₁ := by
            simp only [Pi, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, a, ← measureReal_def]
          rw [hy_Pi]
          have ha_pos : 0 < a i := by
            dsimp only [a]; rw [measureReal_def]; exact ENNReal.toReal_pos hi0 (measure_ne_top g₁ _)
          have hmul := mul_le_mul_of_nonneg_left hjen ha_pos.le
          rw [hmax_Pi, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul] at hmul
          exact hmul
      let cell : Fin N → Set ℝ := fun i => dyadicCell N i
      have hdisj : Pairwise (Function.onFun Disjoint cell) := by
        intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
        obtain ⟨_, _, hu⟩ := dyadicCell_unique hN (dyadicCell_subset_Icc hN i.isLt hxi)
        exact hij ((hu i hxi).trans (hu j hxj).symm)
      have hunion : (⋃ i : Fin N, cell i) = Icc (0 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨_, ⟨i, rfl⟩, hx⟩; exact dyadicCell_subset_Icc hN i.isLt hx
        · intro hx; obtain ⟨i, hi, _⟩ := dyadicCell_unique hN hx; exact mem_iUnion.2 ⟨i, hi⟩
      have hm_cell : ∀ i : Fin N, MeasurableSet (cell i) := fun i => measurableSet_dyadicCell N i
      calc ∑ i : Fin N, a i * max (c - y i) 0
          ≤ ∑ i : Fin N, ∫ m in cell i, max (c - m) 0 ∂g₁ := Finset.sum_le_sum fun i _ => hterm i
        _ = ∫ m in Icc (0 : ℝ) 1, max (c - m) 0 ∂g₁ := by
            rw [← integral_iUnion_fintype hm_cell hdisj (fun i => hint_max.integrableOn), hunion]
        _ = ∫ m, max (c - m) 0 ∂g₁ := by
            rw [← integral_indicator measurableSet_Icc]
            exact integral_congr_ae (hae_g₁.mono fun m hm => Set.indicator_of_mem hm _)
    -- Now define Q_N(μ0) supported on `z j = j / N` for `j : Fin (N + 1)`.
    let z : Fin (N + 1) → ℝ := fun j => (j : ℝ) / (N : ℝ)
    have hz_Icc : ∀ j : Fin (N + 1), z j ∈ Icc (0 : ℝ) 1 := fun j =>
      ⟨div_nonneg (Nat.cast_nonneg j) hNpos.le, (div_le_one hNpos).2 (by exact_mod_cast Nat.lt_succ_iff.1 j.isLt)⟩
    let L_w : Fin N → ℝ := fun k => ∫ θ in dyadicCell N k, (((k : ℝ) + 1) - (N : ℝ) * θ) ∂μ0
    let R_w : Fin N → ℝ := fun k => ∫ θ in dyadicCell N k, ((N : ℝ) * θ - (k : ℝ)) ∂μ0
    have hL0 : ∀ k : Fin N, 0 ≤ L_w k := fun k => by
      refine setIntegral_nonneg (measurableSet_dyadicCell N k) fun θ hθ => ?_
      have hb := (dyadicCell_le_bounds hN k.isLt hθ).2
      have : (N : ℝ) * θ ≤ (k : ℝ) + 1 := by linarith [(le_div_iff₀ hNpos).1 hb]
      linarith
    have hR0 : ∀ k : Fin N, 0 ≤ R_w k := fun k => by
      refine setIntegral_nonneg (measurableSet_dyadicCell N k) fun θ hθ => ?_
      have hb := (dyadicCell_le_bounds hN k.isLt hθ).1
      have : (k : ℝ) ≤ (N : ℝ) * θ := by linarith [(div_le_iff₀ hNpos).1 hb]
      linarith
    have hLR_sum : ∀ k : Fin N, L_w k + R_w k = μ0.real (dyadicCell N k) := fun k => by
      have hi1 : IntegrableOn (fun θ : ℝ => ((k : ℝ) + 1) - (N : ℝ) * θ) (dyadicCell N k) μ0 :=
        ((integrable_const _).sub (hint_id_μ0.const_mul _)).integrableOn
      have hi2 : IntegrableOn (fun θ : ℝ => (N : ℝ) * θ - (k : ℝ)) (dyadicCell N k) μ0 :=
        ((hint_id_μ0.const_mul _).sub (integrable_const _)).integrableOn
      dsimp only [L_w, R_w]
      rw [← integral_add hi1 hi2]
      have h1 : (fun θ : ℝ => (((k : ℝ) + 1) - (N : ℝ) * θ) + ((N : ℝ) * θ - (k : ℝ))) = fun _ => (1 : ℝ) := by
        ext θ; ring
      rw [h1, setIntegral_const, smul_eq_mul, mul_one]
    have hLR_mom : ∀ k : Fin N,
        L_w k * ((k : ℝ) / (N : ℝ)) + R_w k * (((k : ℝ) + 1) / (N : ℝ)) =
          ∫ θ in dyadicCell N k, θ ∂μ0 := fun k => by
      have hi1 : IntegrableOn (fun θ : ℝ => ((k : ℝ) + 1) - (N : ℝ) * θ) (dyadicCell N k) μ0 :=
        ((integrable_const _).sub (hint_id_μ0.const_mul _)).integrableOn
      have hi2 : IntegrableOn (fun θ : ℝ => (N : ℝ) * θ - (k : ℝ)) (dyadicCell N k) μ0 :=
        ((hint_id_μ0.const_mul _).sub (integrable_const _)).integrableOn
      dsimp only [L_w, R_w]
      rw [← integral_mul_const ((k : ℝ) / (N : ℝ)),
        ← integral_mul_const (((k : ℝ) + 1) / (N : ℝ)),
        ← integral_add (hi1.mul_const _) (hi2.mul_const _)]
      refine setIntegral_congr_fun (measurableSet_dyadicCell N k) fun θ _ => ?_
      field_simp [hNpos.ne']
      ring
    let b : Fin (N + 1) → ℝ := fun j =>
      (if hj : (j : ℕ) < N then L_w ⟨j, hj⟩ else 0) +
      (if hj0 : 0 < (j : ℕ) then R_w ⟨j - 1, by omega⟩ else 0)
    have hb0 : ∀ j, 0 ≤ b j := fun j =>
      add_nonneg (by split_ifs with h <;> [exact hL0 _; exact le_rfl])
        (by split_ifs with h <;> [exact hR0 _; exact le_rfl])
    have hb_sum_fn : ∀ f0 : Fin (N + 1) → ℝ,
        ∑ j : Fin (N + 1), b j * f0 j =
          ∑ k : Fin N, (L_w k * f0 ⟨k, Nat.lt_succ_of_lt k.isLt⟩ +
            R_w k * f0 ⟨k + 1, Nat.succ_lt_succ k.isLt⟩) := by
      intro f0
      have hsplit : ∑ j : Fin (N + 1), b j * f0 j =
          (∑ j : Fin (N + 1), (if hj : (j : ℕ) < N then L_w ⟨j, hj⟩ * f0 j else 0)) +
          (∑ j : Fin (N + 1), (if hj0 : 0 < (j : ℕ) then R_w ⟨j - 1, by omega⟩ * f0 j else 0)) := by
        simp_rw [b, add_mul, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.coe_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, add_zero]
        rfl
      · rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
          Nat.succ_pos', Nat.add_sub_cancel]
        rfl
    have hb1 : ∑ j : Fin (N + 1), b j = 1 := by
      have h1 := hb_sum_fn (fun _ => (1 : ℝ))
      simp only [mul_one] at h1
      rw [h1]
      simp_rw [hLR_sum]
      let cell : Fin N → Set ℝ := fun k => dyadicCell N k
      have hdisj : Pairwise (Function.onFun Disjoint cell) := by
        intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
        obtain ⟨_, _, hu⟩ := dyadicCell_unique hN (dyadicCell_subset_Icc hN i.isLt hxi)
        exact hij ((hu i hxi).trans (hu j hxj).symm)
      have hunion : (⋃ k : Fin N, cell k) = Icc (0 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨_, ⟨k, rfl⟩, hx⟩; exact dyadicCell_subset_Icc hN k.isLt hx
        · intro hx; obtain ⟨k, hk, _⟩ := dyadicCell_unique hN hx; exact mem_iUnion.2 ⟨k, hk⟩
      have hm_cell : ∀ k : Fin N, MeasurableSet (cell k) := fun k => measurableSet_dyadicCell N k
      have hm_sum := MeasureTheory.measure_iUnion (μ := μ0) hdisj hm_cell
      rw [hunion, tsum_fintype] at hm_sum
      have hμ0_Icc : μ0 (Icc (0 : ℝ) 1) = 1 := by
        have h := measure_add_measure_compl (μ := μ0) (s := Icc (0 : ℝ) 1) measurableSet_Icc
        rw [hμ0, add_zero, measure_univ] at h
        exact h
      have hsum_enn : ∑ k : Fin N, μ0 (cell k) = 1 := hm_sum.symm.trans hμ0_Icc
      calc ∑ k : Fin N, μ0.real (cell k)
          = ∑ k : Fin N, (μ0 (cell k)).toReal := by simp only [cell, measureReal_def]
        _ = (∑ k : Fin N, μ0 (cell k)).toReal :=
            (ENNReal.toReal_sum (fun k _ => measure_ne_top μ0 _)).symm
        _ = 1 := by rw [hsum_enn, ENNReal.toReal_one]
    have hb_mean : ∑ j : Fin (N + 1), b j * z j = ∫ θ, θ ∂μ0 := by
      rw [hb_sum_fn z]
      have hterm : ∀ k : Fin N, L_w k * z ⟨k, Nat.lt_succ_of_lt k.isLt⟩ +
          R_w k * z ⟨k + 1, Nat.succ_lt_succ k.isLt⟩ = ∫ θ in dyadicCell N k, θ ∂μ0 := by
        intro k; simpa [z] using hLR_mom k
      simp_rw [hterm]
      let cell : Fin N → Set ℝ := fun k => dyadicCell N k
      have hdisj : Pairwise (Function.onFun Disjoint cell) := by
        intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
        obtain ⟨_, _, hu⟩ := dyadicCell_unique hN (dyadicCell_subset_Icc hN i.isLt hxi)
        exact hij ((hu i hxi).trans (hu j hxj).symm)
      have hunion : (⋃ k : Fin N, cell k) = Icc (0 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨_, ⟨k, rfl⟩, hx⟩; exact dyadicCell_subset_Icc hN k.isLt hx
        · intro hx; obtain ⟨k, hk, _⟩ := dyadicCell_unique hN hx; exact mem_iUnion.2 ⟨k, hk⟩
      have hm_cell : ∀ k : Fin N, MeasurableSet (cell k) := fun k => measurableSet_dyadicCell N k
      change (∑ k : Fin N, ∫ θ in cell k, θ ∂μ0) = ∫ θ, θ ∂μ0
      rw [← integral_iUnion_fintype hm_cell hdisj (fun k => hint_id_μ0.integrableOn), hunion,
        ← integral_indicator measurableSet_Icc]
      exact integral_congr_ae (hae_μ0.mono fun θ hθ => Set.indicator_of_mem hθ _)
    have hb_cvx : ∀ c ∈ Icc (0 : ℝ) 1,
        ∫ θ, max (c - θ) 0 ∂μ0 ≤ ∑ j : Fin (N + 1), b j * max (c - z j) 0 := by
      intro c hc
      rw [hb_sum_fn (fun j => max (c - z j) 0)]
      have hint_max : Integrable (fun θ => max (c - θ) 0) μ0 := by
        refine Integrable.of_bound
          ((continuous_const.sub continuous_id).max continuous_const).measurable.aestronglyMeasurable
          (|c| + 1) (hae_μ0.mono fun θ hθ => by
            rw [Real.norm_of_nonneg (le_max_right _ _)]
            exact max_le (by linarith [le_abs_self c, hθ.1]) (by positivity))
      have hterm : ∀ k : Fin N, ∫ θ in dyadicCell N k, max (c - θ) 0 ∂μ0 ≤
          L_w k * max (c - z ⟨k, Nat.lt_succ_of_lt k.isLt⟩) 0 +
            R_w k * max (c - z ⟨k + 1, Nat.succ_lt_succ k.isLt⟩) 0 := by
        intro k
        let fL := max (c - (k : ℝ) / (N : ℝ)) 0
        let fR := max (c - ((k : ℝ) + 1) / (N : ℝ)) 0
        have hcvx_fn : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun θ => max (c - θ) 0) :=
          ((convexOn_const c (convex_Icc 0 1)).sub (convexOn_id (convex_Icc 0 1))).sup
            (convexOn_const 0 (convex_Icc 0 1))
        have hint_L : IntegrableOn (fun θ : ℝ => (((k : ℝ) + 1) - (N : ℝ) * θ) * fL) (dyadicCell N k) μ0 :=
          (((integrable_const _).sub (hint_id_μ0.const_mul _)).mul_const _).integrableOn
        have hint_R : IntegrableOn (fun θ : ℝ => ((N : ℝ) * θ - (k : ℝ)) * fR) (dyadicCell N k) μ0 :=
          (((hint_id_μ0.const_mul _).sub (integrable_const _)).mul_const _).integrableOn
        have hmono : ∫ θ in dyadicCell N k, max (c - θ) 0 ∂μ0 ≤
            ∫ θ in dyadicCell N k, ((((k : ℝ) + 1) - (N : ℝ) * θ) * fL + ((N : ℝ) * θ - (k : ℝ)) * fR) ∂μ0 := by
          refine setIntegral_mono_ae_restrict hint_max.integrableOn (hint_L.add hint_R) ?_
          filter_upwards [ae_restrict_mem (measurableSet_dyadicCell N k)] with θ hθ
          have htb := dyadicCell_le_bounds hN k.isLt hθ
          have hα0 : 0 ≤ ((k : ℝ) + 1) - (N : ℝ) * θ := by
            have : (N : ℝ) * θ ≤ (k : ℝ) + 1 := by linarith [(le_div_iff₀ hNpos).1 htb.2]
            linarith
          have hβ0 : 0 ≤ (N : ℝ) * θ - (k : ℝ) := by
            have : (k : ℝ) ≤ (N : ℝ) * θ := by linarith [(div_le_iff₀ hNpos).1 htb.1]
            linarith
          have hαβ : (((k : ℝ) + 1) - (N : ℝ) * θ) + ((N : ℝ) * θ - (k : ℝ)) = 1 := by ring
          have hθ_comb : (((k : ℝ) + 1) - (N : ℝ) * θ) • ((k : ℝ) / (N : ℝ)) +
              ((N : ℝ) * θ - (k : ℝ)) • (((k : ℝ) + 1) / (N : ℝ)) = θ := by
            simp only [smul_eq_mul]; field_simp [hNpos.ne']; ring
          have hL_Icc : ((k : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le, (div_le_one hNpos).2 (by exact_mod_cast k.isLt.le)⟩
          have hR_Icc : (((k : ℝ) + 1) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast Nat.succ_le_of_lt k.isLt)⟩
          have := hcvx_fn.2 hL_Icc hR_Icc hα0 hβ0 hαβ
          rw [hθ_comb] at this
          simpa [smul_eq_mul, fL, fR] using this
        have heq_rhs : ∫ θ in dyadicCell N k,
            ((((k : ℝ) + 1) - (N : ℝ) * θ) * fL + ((N : ℝ) * θ - (k : ℝ)) * fR) ∂μ0 =
            L_w k * fL + R_w k * fR := by
          rw [integral_add hint_L hint_R,
            integral_mul_const fL,
            integral_mul_const fR]
        simpa [fL, fR, z] using hmono.trans_eq heq_rhs
      let cell : Fin N → Set ℝ := fun k => dyadicCell N k
      have hdisj : Pairwise (Function.onFun Disjoint cell) := by
        intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
        obtain ⟨_, _, hu⟩ := dyadicCell_unique hN (dyadicCell_subset_Icc hN i.isLt hxi)
        exact hij ((hu i hxi).trans (hu j hxj).symm)
      have hunion : (⋃ k : Fin N, cell k) = Icc (0 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨_, ⟨k, rfl⟩, hx⟩; exact dyadicCell_subset_Icc hN k.isLt hx
        · intro hx; obtain ⟨k, hk, _⟩ := dyadicCell_unique hN hx; exact mem_iUnion.2 ⟨k, hk⟩
      calc ∫ θ, max (c - θ) 0 ∂μ0
          = ∫ θ in Icc (0 : ℝ) 1, max (c - θ) 0 ∂μ0 := by
            rw [← integral_indicator measurableSet_Icc]
            have hcongr : ∫ θ, (Icc (0 : ℝ) 1).indicator (fun θ => max (c - θ) 0) θ ∂μ0 =
                ∫ θ, max (c - θ) 0 ∂μ0 :=
              integral_congr_ae (hae_μ0.mono fun θ hθ =>
                Set.indicator_of_mem hθ (fun θ => max (c - θ) 0))
            exact hcongr.symm
        _ = ∑ k : Fin N, ∫ θ in cell k, max (c - θ) 0 ∂μ0 := by
            have hm_cell : ∀ k : Fin N, MeasurableSet (cell k) := fun k => measurableSet_dyadicCell N k
            rw [← hunion]
            exact integral_iUnion_fintype hm_cell hdisj (fun k => hint_max.integrableOn)
        _ ≤ ∑ k : Fin N, (L_w k * max (c - z ⟨k, Nat.lt_succ_of_lt k.isLt⟩) 0 +
              R_w k * max (c - z ⟨k + 1, Nat.succ_lt_succ k.isLt⟩) 0) :=
            Finset.sum_le_sum fun k _ => hterm k
    obtain ⟨w, hw0, hwa, hwb, hwm⟩ := discrete_strassen hN (Nat.succ_pos N) y z hy_Icc hz_Icc
      a b ha0 hb0 ha1 hb1 (by rw [hy_mean_eq, hb_mean, hmean])
      (fun c hc => (ha_cvx c hc).trans ((hmps c hc).trans (hb_cvx c hc)))
    let ρE : Measure E := ∑ i : Fin N, ∑ j : Fin (N + 1),
      ENNReal.ofReal (w i j) • Measure.dirac ((⟨y i, hy_Icc i⟩, ⟨z j, hz_Icc j⟩) : E)
    have hρE_prob : IsProbabilityMeasure ρE := by
      refine ⟨?_⟩
      simp only [ρE, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      have hw_sum : ∑ i : Fin N, ∑ j : Fin (N + 1), ENNReal.ofReal (w i j) =
          ENNReal.ofReal (∑ i : Fin N, ∑ j : Fin (N + 1), w i j) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hw0 i j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => hw0 i j)).symm
      rw [hw_sum]
      simp_rw [hwa, ha1, ENNReal.ofReal_one]
    let ρn : ProbabilityMeasure E := ⟨ρE, hρE_prob⟩
    have hρn_int : ∀ F : E → ℝ, Continuous F → ∫ p : E, F p ∂ρn =
        ∑ i : Fin N, ∑ j : Fin (N + 1), w i j * F (⟨y i, hy_Icc i⟩, ⟨z j, hz_Icc j⟩) := by
      intro F hF
      change ∫ p : E, F p ∂ρE = _
      dsimp only [ρE]
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
      have hdir_int : ∀ pt : E, Integrable F (Measure.dirac pt) := fun pt =>
        Integrable.of_bound hF.measurable.aestronglyMeasurable M
          (Eventually.of_forall fun p => hM p (mem_univ _))
      rw [integral_finsetSum_measure (fun i _ => ?_)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum_measure
          (fun j _ => (hdir_int _).smul_measure ENNReal.ofReal_ne_top)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_smul_measure, integral_dirac' F _ hF.measurable.stronglyMeasurable,
          ENNReal.toReal_ofReal (hw0 i j), smul_eq_mul]
      · exact integrable_finsetSum_measure.2 fun j _ =>
          (hdir_int _).smul_measure ENNReal.ofReal_ne_top
    refine ⟨ρn, ?_, ?_, ?_⟩
    · intro φ
      rw [hρn_int (fun p => φ p.1) (φ.continuous.comp continuous_fst)]
      have hsum_i : ∑ i : Fin N, ∑ j : Fin (N + 1), w i j * φ ⟨y i, hy_Icc i⟩ =
          ∑ i : Fin N, a i * φ ⟨y i, hy_Icc i⟩ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hwa i]
      rw [hsum_i]
      let g_fn : ℝ → ℝ := fun m => if hm : m ∈ Icc (0 : ℝ) 1 then φ ⟨m, hm⟩ else 0
      have hg_int : Integrable g_fn g₁ := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
        let g_ext : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun m => φ ⟨clamp01 m, clamp01_mem_Icc m⟩)
        have hg_ext_meas : Measurable g_ext :=
          (φ.continuous.comp (continuous_clamp01.subtype_mk clamp01_mem_Icc)).measurable.indicator
            measurableSet_Icc
        have hg_eq : g_fn = g_ext := by
          ext m; by_cases hm : m ∈ Icc (0 : ℝ) 1
          · simp only [g_fn, g_ext, dif_pos hm, Set.indicator_of_mem hm]
            exact congrArg φ (Subtype.ext (clamp01_eq_of_mem hm).symm)
          · simp only [g_fn, g_ext, dif_neg hm, Set.indicator_of_notMem hm]
        refine Integrable.of_bound (hg_eq ▸ hg_ext_meas).aestronglyMeasurable M (Eventually.of_forall fun m => ?_)
        dsimp only [g_fn]
        split_ifs with hm
        · exact hM ⟨m, hm⟩ (mem_univ _)
        · rw [norm_zero]; exact (norm_nonneg (φ ⟨0, ⟨le_rfl, zero_le_one⟩⟩)).trans (hM _ (mem_univ _))
      let cell : Fin N → Set ℝ := fun i => dyadicCell N i
      have hdisj : Pairwise (Function.onFun Disjoint cell) := by
        intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
        obtain ⟨_, _, hu⟩ := dyadicCell_unique hN (dyadicCell_subset_Icc hN i.isLt hxi)
        exact hij ((hu i hxi).trans (hu j hxj).symm)
      have hunion : (⋃ i : Fin N, cell i) = Icc (0 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨_, ⟨i, rfl⟩, hx⟩; exact dyadicCell_subset_Icc hN i.isLt hx
        · intro hx; obtain ⟨i, hi, _⟩ := dyadicCell_unique hN hx; exact mem_iUnion.2 ⟨i, hi⟩
      have hg_split : ∫ m, g_fn m ∂g₁ = ∑ i : Fin N, ∫ m in cell i, g_fn m ∂g₁ := by
        calc ∫ m, g_fn m ∂g₁
            = ∫ m in Icc (0 : ℝ) 1, g_fn m ∂g₁ := by
              rw [← integral_indicator measurableSet_Icc]
              have hcongr : ∫ m, (Icc (0 : ℝ) 1).indicator g_fn m ∂g₁ = ∫ m, g_fn m ∂g₁ :=
                integral_congr_ae (hae_g₁.mono fun m hm => Set.indicator_of_mem hm g_fn)
              exact hcongr.symm
          _ = ∑ i : Fin N, ∫ m in cell i, g_fn m ∂g₁ := by
              have hm_cell : ∀ i : Fin N, MeasurableSet (cell i) := fun i => measurableSet_dyadicCell N i
              rw [← hunion]
              exact integral_iUnion_fintype hm_cell hdisj (fun i => hg_int.integrableOn)
      let ω := sSup (Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0)
      have hω_bdd : BddAbove (Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
          if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0) := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
        refine ⟨2 * M, ?_⟩
        rintro _ ⟨p, rfl⟩
        dsimp only
        split_ifs
        · calc |φ p.1 - φ p.2| ≤ |φ p.1| + |φ p.2| := abs_sub _ _
            _ ≤ M + M := add_le_add (hM p.1 (mem_univ _)) (hM p.2 (mem_univ _))
            _ = 2 * M := by ring
        · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (mem_univ _))
          linarith
      have hterm_bd : ∀ i : Fin N,
          |a i * φ ⟨y i, hy_Icc i⟩ - ∫ m in cell i, g_fn m ∂g₁| ≤ a i * ω := by
        intro i
        have hconst : a i * φ ⟨y i, hy_Icc i⟩ = ∫ _m in cell i, φ ⟨y i, hy_Icc i⟩ ∂g₁ := by
          simp [a, cell]
        rw [hconst, ← integral_sub (integrable_const _) hg_int.integrableOn]
        calc |∫ m in cell i, (φ ⟨y i, hy_Icc i⟩ - g_fn m) ∂g₁|
            ≤ ∫ m in cell i, |φ ⟨y i, hy_Icc i⟩ - g_fn m| ∂g₁ := abs_integral_le_integral_abs
          _ ≤ ∫ _m in cell i, ω ∂g₁ := by
              refine setIntegral_mono_ae_restrict ((integrable_const _).sub hg_int.integrableOn).abs
                (integrable_const _) ?_
              filter_upwards [ae_restrict_mem (measurableSet_dyadicCell N i)] with m hm
              have hm_Icc := dyadicCell_subset_Icc hN i.isLt hm
              have hmb := dyadicCell_le_bounds hN i.isLt hm
              have hyb := hy_cell i
              have hdist : |y i - m| ≤ 1 / ((n : ℝ) + 1) := by
                have hdiv : ((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ) = 1 / ((n : ℝ) + 1) := by
                  dsimp [N]; push_cast; field_simp; ring
                rw [abs_le]
                constructor <;> linarith [hyb.1, hyb.2, hmb.1, hmb.2]
              dsimp only [g_fn]; rw [dif_pos hm_Icc]
              refine le_csSup hω_bdd ⟨(⟨y i, hy_Icc i⟩, ⟨m, hm_Icc⟩), ?_⟩
              dsimp only; rw [if_pos hdist]
          _ = a i * ω := by simp [a, cell]
      rw [hg_split, ← Finset.sum_sub_distrib]
      calc |∑ i : Fin N, (a i * φ ⟨y i, hy_Icc i⟩ - ∫ m in cell i, g_fn m ∂g₁)|
          ≤ ∑ i : Fin N, |a i * φ ⟨y i, hy_Icc i⟩ - ∫ m in cell i, g_fn m ∂g₁| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, a i * ω := Finset.sum_le_sum fun i _ => hterm_bd i
        _ = ω := by rw [← Finset.sum_mul, ha1, one_mul]
    · intro φ
      rw [hρn_int (fun p => φ p.2) (φ.continuous.comp continuous_snd)]
      have hsum_j : ∑ i : Fin N, ∑ j : Fin (N + 1), w i j * φ ⟨z j, hz_Icc j⟩ =
          ∑ j : Fin (N + 1), b j * φ ⟨z j, hz_Icc j⟩ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, hwb j]
      rw [hsum_j, hb_sum_fn (fun j => φ ⟨z j, hz_Icc j⟩)]
      let g_fn : ℝ → ℝ := fun θ => if hθ : θ ∈ Icc (0 : ℝ) 1 then φ ⟨θ, hθ⟩ else 0
      have hg_int : Integrable g_fn μ0 := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
        let g_ext : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun θ => φ ⟨clamp01 θ, clamp01_mem_Icc θ⟩)
        have hg_ext_meas : Measurable g_ext :=
          (φ.continuous.comp (continuous_clamp01.subtype_mk clamp01_mem_Icc)).measurable.indicator
            measurableSet_Icc
        have hg_eq : g_fn = g_ext := by
          ext θ; by_cases hθ : θ ∈ Icc (0 : ℝ) 1
          · simp only [g_fn, g_ext, dif_pos hθ, Set.indicator_of_mem hθ]
            exact congrArg φ (Subtype.ext (clamp01_eq_of_mem hθ).symm)
          · simp only [g_fn, g_ext, dif_neg hθ, Set.indicator_of_notMem hθ]
        refine Integrable.of_bound (hg_eq ▸ hg_ext_meas).aestronglyMeasurable M (Eventually.of_forall fun θ => ?_)
        dsimp only [g_fn]
        split_ifs with hθ
        · exact hM ⟨θ, hθ⟩ (mem_univ _)
        · rw [norm_zero]; exact (norm_nonneg (φ ⟨0, ⟨le_rfl, zero_le_one⟩⟩)).trans (hM _ (mem_univ _))
      let cell : Fin N → Set ℝ := fun k => dyadicCell N k
      have hdisj : Pairwise (Function.onFun Disjoint cell) := by
        intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
        obtain ⟨_, _, hu⟩ := dyadicCell_unique hN (dyadicCell_subset_Icc hN i.isLt hxi)
        exact hij ((hu i hxi).trans (hu j hxj).symm)
      have hunion : (⋃ k : Fin N, cell k) = Icc (0 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨_, ⟨k, rfl⟩, hx⟩; exact dyadicCell_subset_Icc hN k.isLt hx
        · intro hx; obtain ⟨k, hk, _⟩ := dyadicCell_unique hN hx; exact mem_iUnion.2 ⟨k, hk⟩
      have hg_split : ∫ θ, g_fn θ ∂μ0 = ∑ k : Fin N, ∫ θ in cell k, g_fn θ ∂μ0 := by
        calc ∫ θ, g_fn θ ∂μ0
            = ∫ θ in Icc (0 : ℝ) 1, g_fn θ ∂μ0 := by
              rw [← integral_indicator measurableSet_Icc]
              have hcongr : ∫ θ, (Icc (0 : ℝ) 1).indicator g_fn θ ∂μ0 = ∫ θ, g_fn θ ∂μ0 :=
                integral_congr_ae (hae_μ0.mono fun θ hθ => Set.indicator_of_mem hθ g_fn)
              exact hcongr.symm
          _ = ∑ k : Fin N, ∫ θ in cell k, g_fn θ ∂μ0 := by
              have hm_cell : ∀ k : Fin N, MeasurableSet (cell k) := fun k => measurableSet_dyadicCell N k
              rw [← hunion]
              exact integral_iUnion_fintype hm_cell hdisj (fun k => hg_int.integrableOn)
      let ω := sSup (Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0)
      have hω_bdd : BddAbove (Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
          if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0) := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
        refine ⟨2 * M, ?_⟩
        rintro _ ⟨p, rfl⟩
        dsimp only
        split_ifs
        · calc |φ p.1 - φ p.2| ≤ |φ p.1| + |φ p.2| := abs_sub _ _
            _ ≤ M + M := add_le_add (hM p.1 (mem_univ _)) (hM p.2 (mem_univ _))
            _ = 2 * M := by ring
        · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (mem_univ _))
          linarith
      have hterm_bd : ∀ k : Fin N,
          |(L_w k * φ ⟨z ⟨k, Nat.lt_succ_of_lt k.isLt⟩, hz_Icc _⟩ +
              R_w k * φ ⟨z ⟨k + 1, Nat.succ_lt_succ k.isLt⟩, hz_Icc _⟩) -
            ∫ θ in cell k, g_fn θ ∂μ0| ≤ μ0.real (cell k) * ω := by
        intro k
        let fL := φ ⟨z ⟨k, Nat.lt_succ_of_lt k.isLt⟩, hz_Icc _⟩
        let fR := φ ⟨z ⟨k + 1, Nat.succ_lt_succ k.isLt⟩, hz_Icc _⟩
        have hint_L : IntegrableOn (fun θ : ℝ => (((k : ℝ) + 1) - (N : ℝ) * θ) * fL) (cell k) μ0 :=
          (((integrable_const _).sub (hint_id_μ0.const_mul _)).mul_const _).integrableOn
        have hint_R : IntegrableOn (fun θ : ℝ => ((N : ℝ) * θ - (k : ℝ)) * fR) (cell k) μ0 :=
          (((hint_id_μ0.const_mul _).sub (integrable_const _)).mul_const _).integrableOn
        have heq_lhs : L_w k * fL + R_w k * fR =
            ∫ θ in cell k, ((((k : ℝ) + 1) - (N : ℝ) * θ) * fL +
              ((N : ℝ) * θ - (k : ℝ)) * fR) ∂μ0 := by
          change (∫ θ in cell k, (((k : ℝ) + 1) - (N : ℝ) * θ) ∂μ0) * fL +
              (∫ θ in cell k, ((N : ℝ) * θ - (k : ℝ)) ∂μ0) * fR = _
          rw [integral_add hint_L hint_R, integral_mul_const fL, integral_mul_const fR]
        have hint_LR : IntegrableOn (fun θ : ℝ => (((k : ℝ) + 1) - (N : ℝ) * θ) * fL +
            ((N : ℝ) * θ - (k : ℝ)) * fR) (cell k) μ0 := hint_L.add hint_R
        change |(L_w k * fL + R_w k * fR) - ∫ θ in cell k, g_fn θ ∂μ0| ≤ _
        rw [heq_lhs, ← integral_sub hint_LR hg_int.integrableOn]
        calc |∫ θ in cell k,
                (((((k : ℝ) + 1) - (N : ℝ) * θ) * fL + ((N : ℝ) * θ - (k : ℝ)) * fR) - g_fn θ) ∂μ0|
            ≤ ∫ θ in cell k,
                |((((k : ℝ) + 1) - (N : ℝ) * θ) * fL + ((N : ℝ) * θ - (k : ℝ)) * fR) - g_fn θ| ∂μ0 :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _θ in cell k, ω ∂μ0 := by
              refine setIntegral_mono_ae_restrict ((hint_L.add hint_R).sub hg_int.integrableOn).abs
                (integrable_const _) ?_
              filter_upwards [ae_restrict_mem (measurableSet_dyadicCell N k)] with θ hθ
              have hθ_Icc := dyadicCell_subset_Icc hN k.isLt hθ
              have htb := dyadicCell_le_bounds hN k.isLt hθ
              have hα0 : 0 ≤ ((k : ℝ) + 1) - (N : ℝ) * θ := by
                linarith [(le_div_iff₀ hNpos).1 htb.2]
              have hβ0 : 0 ≤ (N : ℝ) * θ - (k : ℝ) := by
                linarith [(div_le_iff₀ hNpos).1 htb.1]
              have hαβ : (((k : ℝ) + 1) - (N : ℝ) * θ) + ((N : ℝ) * θ - (k : ℝ)) = 1 := by ring
              have hd1 : |z ⟨k, Nat.lt_succ_of_lt k.isLt⟩ - θ| ≤ 1 / ((n : ℝ) + 1) := by
                have hdiv : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / ((n : ℝ) + 1) := by
                  dsimp [N]; push_cast; field_simp; ring
                dsimp [z]; rw [abs_le]; constructor <;> linarith [htb.1, htb.2]
              have hd2 : |z ⟨k + 1, Nat.succ_lt_succ k.isLt⟩ - θ| ≤ 1 / ((n : ℝ) + 1) := by
                have hdiv : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / ((n : ℝ) + 1) := by
                  dsimp [N]; push_cast; field_simp; ring
                dsimp [z]; push_cast; rw [abs_le]; constructor <;> linarith [htb.1, htb.2]
              have hbd1 : |fL - g_fn θ| ≤ ω := by
                dsimp only [g_fn]; rw [dif_pos hθ_Icc]
                refine le_csSup hω_bdd ⟨(⟨z ⟨k, Nat.lt_succ_of_lt k.isLt⟩, hz_Icc _⟩, ⟨θ, hθ_Icc⟩), ?_⟩
                dsimp only [fL]; rw [if_pos hd1]
              have hbd2 : |fR - g_fn θ| ≤ ω := by
                dsimp only [g_fn]; rw [dif_pos hθ_Icc]
                refine le_csSup hω_bdd ⟨(⟨z ⟨k + 1, Nat.succ_lt_succ k.isLt⟩, hz_Icc _⟩, ⟨θ, hθ_Icc⟩), ?_⟩
                dsimp only [fR]; rw [if_pos hd2]
              have heq_conv :
                  ((((k : ℝ) + 1) - (N : ℝ) * θ) * fL + ((N : ℝ) * θ - (k : ℝ)) * fR) - g_fn θ =
                  (((k : ℝ) + 1) - (N : ℝ) * θ) * (fL - g_fn θ) +
                    ((N : ℝ) * θ - (k : ℝ)) * (fR - g_fn θ) := by
                have hg_split1 : g_fn θ =
                    (((k : ℝ) + 1) - (N : ℝ) * θ) * g_fn θ + ((N : ℝ) * θ - (k : ℝ)) * g_fn θ := by
                  calc g_fn θ = 1 * g_fn θ := (one_mul _).symm
                    _ = ((((k : ℝ) + 1) - (N : ℝ) * θ) + ((N : ℝ) * θ - (k : ℝ))) * g_fn θ := by
                        rw [hαβ]
                    _ = _ := by ring
                linarith [hg_split1]
              rw [heq_conv]
              calc |(((k : ℝ) + 1) - (N : ℝ) * θ) * (fL - g_fn θ) + ((N : ℝ) * θ - (k : ℝ)) * (fR - g_fn θ)|
                  ≤ |(((k : ℝ) + 1) - (N : ℝ) * θ) * (fL - g_fn θ)| +
                      |((N : ℝ) * θ - (k : ℝ)) * (fR - g_fn θ)| := abs_add_le _ _
                _ = (((k : ℝ) + 1) - (N : ℝ) * θ) * |fL - g_fn θ| +
                      ((N : ℝ) * θ - (k : ℝ)) * |fR - g_fn θ| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hβ0]
                _ ≤ (((k : ℝ) + 1) - (N : ℝ) * θ) * ω + ((N : ℝ) * θ - (k : ℝ)) * ω :=
                    add_le_add (mul_le_mul_of_nonneg_left hbd1 hα0) (mul_le_mul_of_nonneg_left hbd2 hβ0)
                _ = ω := by calc _ = ((((k : ℝ) + 1) - (N : ℝ) * θ) + ((N : ℝ) * θ - (k : ℝ))) * ω := by ring
                  _ = ω := by rw [hαβ, one_mul]
          _ = μ0.real (cell k) * ω := by simp [cell]
      have hsum_μ0 : ∑ k : Fin N, μ0.real (cell k) = 1 := by
        simp_rw [cell, ← hLR_sum]
        have := hb_sum_fn (fun _ => (1 : ℝ))
        simpa [hb1] using this.symm
      rw [hg_split, ← Finset.sum_sub_distrib]
      calc |∑ k : Fin N, ((L_w k * φ ⟨z ⟨k, Nat.lt_succ_of_lt k.isLt⟩, hz_Icc _⟩ +
              R_w k * φ ⟨z ⟨k + 1, Nat.succ_lt_succ k.isLt⟩, hz_Icc _⟩) -
              ∫ θ in cell k, g_fn θ ∂μ0)|
          ≤ ∑ k : Fin N, |(L_w k * φ ⟨z ⟨k, Nat.lt_succ_of_lt k.isLt⟩, hz_Icc _⟩ +
              R_w k * φ ⟨z ⟨k + 1, Nat.succ_lt_succ k.isLt⟩, hz_Icc _⟩) -
              ∫ θ in cell k, g_fn θ ∂μ0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin N, μ0.real (cell k) * ω := Finset.sum_le_sum fun k _ => hterm_bd k
        _ = ω := by rw [← Finset.sum_mul, hsum_μ0, one_mul]
    · intro ψ
      rw [hρn_int (fun p => ((p.2 : ℝ) - (p.1 : ℝ)) * ψ p.1)
        (((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_fst)).mul
          (ψ.continuous.comp continuous_fst))]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hterm : ∀ j : Fin (N + 1), w i j * ((z j - y i) * ψ ⟨y i, hy_Icc i⟩) =
          (w i j * z j - w i j * y i) * ψ ⟨y i, hy_Icc i⟩ := fun j => by ring
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hwm i, hwa i, sub_self, zero_mul]
  choose ρn hρn1 hρn2 hρn_mart using build_approx
  -- Take a cluster point `ρ_lim : ProbabilityMeasure E` of `ρn` as `n → ∞`.
  obtain ⟨ρ_lim, _, hclust⟩ := isCompact_univ.exists_clusterPt (f := atTop.map ρn)
    (le_principal_iff.2 Filter.univ_mem)
  let G := 𝓝 ρ_lim ⊓ atTop.map ρn
  haveI : G.NeBot := hclust
  have hmod_tend : ∀ φ : C(Icc (0 : ℝ) 1, ℝ), Tendsto (fun n : ℕ =>
      sSup (Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0)) atTop (𝓝 0) := by
    intro φ
    have huc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous φ.continuous
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (by linarith)
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
    refine ⟨N₀, fun n hn => ?_⟩
    have hbd : ∀ p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
        (if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0) ≤ ε / 2 := by
      intro p
      split_ifs with hp
      · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        have hdist : dist p.1 p.2 < δ := by
          change |(p.1 : ℝ) - (p.2 : ℝ)| < δ
          exact hp.trans_lt (h1.trans_lt hN₀)
        exact (hδ_spec hdist).le
      · positivity
    let p0 : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := (⟨0, ⟨le_rfl, zero_le_one⟩⟩, ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
    have hne : (Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0).Nonempty :=
      ⟨_, ⟨p0, rfl⟩⟩
    have h0_mem : (0 : ℝ) ∈ Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0 := by
      refine ⟨p0, ?_⟩
      simp [p0]
    have hnonneg : 0 ≤ sSup (Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0) :=
      le_csSup ⟨ε / 2, by rintro _ ⟨p, rfl⟩; exact hbd p⟩ h0_mem
    have hle : sSup (Set.range fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) then |φ p.1 - φ p.2| else 0) ≤ ε / 2 :=
      csSup_le hne (by rintro _ ⟨p, rfl⟩; exact hbd p)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hle.trans_lt (by linarith)
  -- Push `ρ_lim : ProbabilityMeasure E` to `ℝ × ℝ`.
  let embed : E → ℝ × ℝ := fun p => ((p.1 : ℝ), (p.2 : ℝ))
  have hembed_meas : Measurable embed :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)
  let ρ : Measure (ℝ × ℝ) := (ρ_lim : Measure E).map embed
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hembed_meas.aemeasurable
  have hρ_supp : ρ (Icc 0 1 ×ˢ Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hembed_meas (isClosed_Icc.prod isClosed_Icc).measurableSet.compl]
    have hemp : embed ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext p
      have h1 := p.1.2
      have h2 := p.2.2
      simp only [mem_Icc] at h1 h2
      simp [embed, h1.1, h1.2, h2.1, h2.2]
    rw [hemp, measure_empty]
  have hρ_int_eq : ∀ (F : C(E, ℝ)) (L : ℝ),
      Tendsto (fun n => ∫ p : E, F p ∂ρn n) atTop (𝓝 L) →
      ∫ p : E, F p ∂ρ_lim = L := by
    intro F L hFL
    let Fb : E →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact F
    have h1 : Tendsto (fun μ : ProbabilityMeasure E => ∫ p, Fb p ∂μ) G (𝓝 (∫ p, Fb p ∂ρ_lim)) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
        (tendsto_id.mono_left inf_le_left)) Fb
    have hFL' : Tendsto (fun μ : ProbabilityMeasure E => ∫ p, Fb p ∂μ) (atTop.map ρn) (𝓝 L) := hFL
    have h2 : Tendsto (fun μ : ProbabilityMeasure E => ∫ p, Fb p ∂μ) G (𝓝 L) :=
      hFL'.mono_left inf_le_right
    exact tendsto_nhds_unique h1 h2
  let I : Set ℝ := Icc (0 : ℝ) 1
  letI : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
  let restrictProb : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → μ Iᶜ = 0 →
      {ν : ProbabilityMeasure I // (ν : Measure I).map Subtype.val = μ ∧
        ∀ φ : C(I, ℝ), ∫ x : I, φ x ∂ν =
          ∫ x : ℝ, (if hx : x ∈ I then φ ⟨x, hx⟩ else 0) ∂μ} := by
    intro μ hμ_prob hμ_supp
    let μI : Measure I := μ.comap Subtype.val
    have hme : MeasurableEmbedding (Subtype.val : I → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hmap : μI.map Subtype.val = μ := by
      ext s hs
      rw [Measure.map_apply measurable_subtype_coe hs, hme.comap_apply μ (Subtype.val ⁻¹' s)]
      have himg : (Subtype.val : I → ℝ) '' ((Subtype.val : I → ℝ) ⁻¹' s) = s ∩ I := by
        ext x; simp [I, and_comm]
      rw [himg]
      have hdiff : μ (s \ I) = 0 := measure_mono_null (fun _ hx => hx.2) hμ_supp
      have hsplit := measure_inter_add_diff s (t := I) measurableSet_Icc (μ := μ)
      rw [hdiff, add_zero] at hsplit
      exact hsplit
    have hμI_prob : IsProbabilityMeasure μI := by
      refine ⟨?_⟩
      rw [hme.comap_apply μ Set.univ, Set.image_univ, Subtype.range_coe]
      have h1 : μ I + μ Iᶜ = μ univ := measure_add_measure_compl measurableSet_Icc
      rw [hμ_supp, add_zero, measure_univ] at h1
      exact h1
    refine ⟨⟨μI, hμI_prob⟩, hmap, fun φ => ?_⟩
    let φ_ext : ℝ → ℝ := I.indicator (fun x => φ ⟨clamp01 x, clamp01_mem_Icc x⟩)
    have hφ_ext_meas : Measurable φ_ext :=
      (φ.continuous.comp (continuous_clamp01.subtype_mk clamp01_mem_Icc)).measurable.indicator
        measurableSet_Icc
    have hφ_ext_eq : ∀ x : ℝ, φ_ext x = (if hx : x ∈ I then φ ⟨x, hx⟩ else 0) := by
      intro x
      by_cases hx : x ∈ I
      · simp only [φ_ext, Set.indicator_of_mem hx, dif_pos hx]
        congr 1; ext; exact clamp01_eq_of_mem hx
      · simp [φ_ext, Set.indicator_of_notMem hx, dif_neg hx]
    simp_rw [← hφ_ext_eq]
    conv_rhs => rw [← hmap, integral_map measurable_subtype_coe.aemeasurable hφ_ext_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hxI : (x : ℝ) ∈ I := x.2
    simp only [φ_ext, Set.indicator_of_mem hxI]
    exact congrArg φ (Subtype.ext (clamp01_eq_of_mem hxI).symm)
  have hprobI_ext : ∀ (ν₁ ν₂ : ProbabilityMeasure I),
      (∀ φ : C(I, ℝ), ∫ x : I, φ x ∂ν₁ = ∫ x : I, φ x ∂ν₂) → ν₁ = ν₂ := by
    intro ν₁ ν₂ heq
    have ht1 : Tendsto (fun _ : ℕ => ν₁) atTop (𝓝 ν₁) := tendsto_const_nhds
    have ht2 : Tendsto (fun _ : ℕ => ν₁) atTop (𝓝 ν₂) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro φ
      have heq' : ∫ x : I, φ x ∂ν₁ = ∫ x : I, φ x ∂ν₂ := heq φ.toContinuousMap
      rw [heq']
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  obtain ⟨g₁I, hg₁I_map, hg₁I_int⟩ := restrictProb g₁ ‹IsProbabilityMeasure g₁› hg₁
  obtain ⟨μ0I, hμ0I_map, hμ0I_int⟩ := restrictProb μ0 ‹IsProbabilityMeasure μ0› hμ0
  have hfst : ρ.fst = g₁ := by
    let ν₁ : ProbabilityMeasure I :=
      ⟨(ρ_lim : Measure E).map Prod.fst, Measure.isProbabilityMeasure_map continuous_fst.aemeasurable⟩
    have hν₁_eq : ν₁ = g₁I := by
      refine hprobI_ext ν₁ g₁I fun φ => ?_
      let F : C(E, ℝ) := ⟨fun p => φ p.1, φ.continuous.comp continuous_fst⟩
      have h_lhs : ∫ x : I, φ x ∂ν₁ = ∫ p : E, F p ∂ρ_lim := by
        change ∫ x : I, φ x ∂((ρ_lim : Measure E).map Prod.fst) = _
        exact integral_map continuous_fst.aemeasurable φ.continuous.measurable.aestronglyMeasurable
      have h_tend : Tendsto (fun n => ∫ p : E, F p ∂ρn n) atTop
          (𝓝 (∫ m, (if hm : m ∈ I then φ ⟨m, hm⟩ else 0) ∂g₁)) := by
        rw [Metric.tendsto_atTop]
        have hmod := Metric.tendsto_atTop.1 (hmod_tend φ)
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := hmod ε hε
        refine ⟨N₀, fun n hn => ?_⟩
        have hbd := (hρn1 n φ).trans_lt (by
          have h := hN₀ n hn
          rw [Real.dist_eq, sub_zero] at h
          exact (le_abs_self _).trans_lt h)
        dsimp only [I, F]
        simpa [Real.dist_eq] using hbd
      rw [h_lhs, hρ_int_eq F _ h_tend, ← hg₁I_int φ]
    have hmap_eq : ((ρ_lim : Measure E).map Prod.fst).map Subtype.val = (g₁I : Measure I).map Subtype.val :=
      congrArg (fun ν : ProbabilityMeasure I => (ν : Measure I).map Subtype.val) hν₁_eq
    rw [hg₁I_map] at hmap_eq
    dsimp only [Measure.fst, ρ]
    rw [Measure.map_map continuous_fst.measurable hembed_meas, ← hmap_eq,
      Measure.map_map measurable_subtype_coe continuous_fst.measurable]
    rfl
  have hsnd : ρ.snd = μ0 := by
    let ν₂ : ProbabilityMeasure I :=
      ⟨(ρ_lim : Measure E).map Prod.snd, Measure.isProbabilityMeasure_map continuous_snd.aemeasurable⟩
    have hν₂_eq : ν₂ = μ0I := by
      refine hprobI_ext ν₂ μ0I fun φ => ?_
      let F : C(E, ℝ) := ⟨fun p => φ p.2, φ.continuous.comp continuous_snd⟩
      have h_lhs : ∫ x : I, φ x ∂ν₂ = ∫ p : E, F p ∂ρ_lim := by
        change ∫ x : I, φ x ∂((ρ_lim : Measure E).map Prod.snd) = _
        exact integral_map continuous_snd.aemeasurable φ.continuous.measurable.aestronglyMeasurable
      have h_tend : Tendsto (fun n => ∫ p : E, F p ∂ρn n) atTop
          (𝓝 (∫ θ, (if hθ : θ ∈ I then φ ⟨θ, hθ⟩ else 0) ∂μ0)) := by
        rw [Metric.tendsto_atTop]
        have hmod := Metric.tendsto_atTop.1 (hmod_tend φ)
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := hmod ε hε
        refine ⟨N₀, fun n hn => ?_⟩
        have hbd := (hρn2 n φ).trans_lt (by
          have h := hN₀ n hn
          rw [Real.dist_eq, sub_zero] at h
          exact (le_abs_self _).trans_lt h)
        dsimp only [I, F]
        simpa [Real.dist_eq] using hbd
      rw [h_lhs, hρ_int_eq F _ h_tend, ← hμ0I_int φ]
    have hmap_eq : ((ρ_lim : Measure E).map Prod.snd).map Subtype.val = (μ0I : Measure I).map Subtype.val :=
      congrArg (fun ν : ProbabilityMeasure I => (ν : Measure I).map Subtype.val) hν₂_eq
    rw [hμ0I_map] at hmap_eq
    dsimp only [Measure.snd, ρ]
    rw [Measure.map_map continuous_snd.measurable hembed_meas, ← hmap_eq,
      Measure.map_map measurable_subtype_coe continuous_snd.measurable]
    rfl
  refine ⟨ρ, ‹IsProbabilityMeasure ρ›, hρ_supp, hfst, hsnd, fun ψ => ?_⟩
  let F : C(E, ℝ) :=
    ⟨fun p => ((p.2 : ℝ) - (p.1 : ℝ)) * ψ p.1,
      ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp continuous_fst)).mul (ψ.continuous.comp continuous_fst)⟩
  have hF_0 : ∫ p : E, F p ∂ρ_lim = 0 := by
    refine hρ_int_eq F 0 ?_
    have hconst : (fun n : ℕ => ∫ p : E, F p ∂ρn n) = fun _ => 0 := funext fun n => hρn_mart n ψ
    rw [hconst]
    exact tendsto_const_nhds
  let Gfn : ℝ × ℝ → ℝ := (I ×ˢ I).indicator (fun p => (p.2 - p.1) * ψ ⟨clamp01 p.1, clamp01_mem_Icc p.1⟩)
  have hGfn_meas : Measurable Gfn :=
    (((continuous_snd.sub continuous_fst).mul
      (ψ.continuous.comp (continuous_clamp01.comp continuous_fst |>.subtype_mk
        fun p => clamp01_mem_Icc p.1))).measurable).indicator (measurableSet_Icc.prod measurableSet_Icc)
  have hGfn_eq : ∀ p : ℝ × ℝ,
      (if h : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 then (p.2 - p.1) * ψ ⟨p.1, h.1⟩ else 0) = Gfn p := by
    intro p
    by_cases hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    · have hpI : p ∈ I ×ˢ I := hp
      simp only [Gfn, Set.indicator_of_mem hpI, dif_pos hp]
      exact congrArg ((p.2 - p.1) * ψ ·) (Subtype.ext (clamp01_eq_of_mem hp.1).symm)
    · have hpI : p ∉ I ×ˢ I := hp
      simp only [Gfn, Set.indicator_of_notMem hpI, dif_neg hp]
  rw [congrArg (fun f : ℝ × ℝ → ℝ => ∫ p, f p ∂ρ) (funext hGfn_eq)]
  dsimp only [ρ]
  rw [integral_map hembed_meas.aemeasurable hGfn_meas.aestronglyMeasurable]
  have hcongr : (fun p : E => Gfn (embed p)) = fun p => F p := by
    ext p
    have hp : embed p ∈ I ×ˢ I := ⟨p.1.2, p.2.2⟩
    simp only [Gfn, Set.indicator_of_mem hp, embed, F]
    exact congrArg (((p.2 : ℝ) - (p.1 : ℝ)) * ψ ·) (Subtype.ext (clamp01_eq_of_mem p.1.2))
  rw [hcongr, hF_0]


/-! ## Section 4: Backward Direction (`InDeltaMu0 g → MPS g → ∃ f, InDeltaMu0B f ∧ meanProj f = g`) -/

private lemma lemma_7_bw (C : ContModel) (hμ0 : IsProbabilityMeasure C.μ0)
    (hμ0s : C.μ0 (Icc 0 1)ᶜ = 0)
    (g : Measure (ℝ × ℝ)) (hg : C.InDeltaMu0 g) (hmps : C.MPS g) :
    ∃ f : Measure (Measure ℝ × ℝ), C.InDeltaMu0B f ∧ meanProj f = g := by
  haveI : IsProbabilityMeasure g := hg.1
  let g₁ : Measure ℝ := g.map Prod.fst
  haveI : IsProbabilityMeasure g₁ := Measure.isProbabilityMeasure_map continuous_fst.aemeasurable
  have hg_dm : g C.Dmᶜ = 0 := hg.2.1
  have hg₁_supp : g₁ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply continuous_fst.measurable measurableSet_Icc.compl]
    exact measure_mono_null (fun p hp => fun h => hp h.1) hg_dm
  have hae_g₁ : ∀ᵐ m ∂g₁, m ∈ Icc (0 : ℝ) 1 := ae_iff.2 hg₁_supp
  have hmean : ∫ m, m ∂g₁ = ∫ θ, θ ∂C.μ0 := by
    change ∫ m, id m ∂(g.map Prod.fst) = ∫ θ, θ ∂C.μ0
    rw [integral_map continuous_fst.aemeasurable continuous_id.measurable.aestronglyMeasurable]
    exact hg.2.2
  have hmps_ineq : ∀ c ∈ Icc (0 : ℝ) 1, ∫ m, max (c - m) 0 ∂g₁ ≤ ∫ θ, max (c - θ) 0 ∂C.μ0 := by
    intro c hc
    have h_g_eq_g₁ : ∀ x : ℝ, g.real (Icc (0 : ℝ) x ×ˢ univ) = g₁.real (Icc (0 : ℝ) x) := by
      intro x
      rw [measureReal_def, measureReal_def, Measure.map_apply continuous_fst.measurable measurableSet_Icc]
      exact congrArg (fun S => (g S).toReal) (by ext p; simp [mem_prod, mem_Icc])
    have hint1 : IntervalIntegrable (fun x => C.μ0.real (Icc 0 x)) volume 0 c :=
      Monotone.intervalIntegrable fun a b hab =>
        measureReal_mono (Icc_subset_Icc_right hab) (measure_ne_top _ _)
    have hint2 : IntervalIntegrable (fun x => g.real (Icc 0 x ×ˢ univ)) volume 0 c :=
      Monotone.intervalIntegrable fun a b hab =>
        measureReal_mono (Set.prod_mono (Icc_subset_Icc_right hab) Subset.rfl) (measure_ne_top _ _)
    have h0 := hmps c hc
    dsimp only [ContModel.mpsSlack] at h0
    rw [intervalIntegral.integral_sub hint1 hint2, mps_identity hμ0s hc] at h0
    have heq_fn : (fun x => g.real (Icc 0 x ×ˢ univ)) = fun x => g₁.real (Icc 0 x) :=
      funext h_g_eq_g₁
    rw [heq_fn, mps_identity hg₁_supp hc] at h0
    linarith
  obtain ⟨ρ, hρ_prob, hρ_supp, hρ_fst, hρ_snd, hρ_mart⟩ :=
    strassen_1d g₁ C.μ0 hg₁_supp hμ0s hmean hmps_ineq
  haveI : IsProbabilityMeasure ρ := hρ_prob
  let κ : ProbabilityTheory.Kernel ℝ ℝ := ρ.condKernel
  have hκ_prob : ∀ m, IsProbabilityMeasure (κ m) := fun m => inferInstance
  have hκ_supp : ∀ᵐ m ∂g₁, κ m (Icc (0 : ℝ) 1)ᶜ = 0 := by
    have hlint : ∫⁻ m, κ m (Icc (0 : ℝ) 1)ᶜ ∂ρ.fst = ρ (univ ×ˢ (Icc (0 : ℝ) 1)ᶜ) := by
      have h := Measure.setLIntegral_condKernel_eq_measure_prod (ρ := ρ) (s := univ)
        (t := (Icc (0 : ℝ) 1)ᶜ) MeasurableSet.univ measurableSet_Icc.compl
      rwa [Measure.restrict_univ] at h
    have h0 : ρ (univ ×ˢ (Icc (0 : ℝ) 1)ᶜ) = 0 :=
      measure_mono_null (fun p hp => fun h => hp.2 h.2) hρ_supp
    rw [h0] at hlint
    rw [← hρ_fst]
    exact (lintegral_eq_zero_iff (ProbabilityTheory.Kernel.measurable_coe κ measurableSet_Icc.compl)).1 hlint
  have hκ_bel : ∀ᵐ m ∂g₁, isBel (κ m) :=
    hκ_supp.mono fun m hm => ⟨measure_univ, hm⟩
  -- Show `∀ᵐ m ∂g₁, meanOf (κ m) = m`.
  have hint_ρ_diff : Integrable (fun p : ℝ × ℝ => p.2 - p.1) ρ := by
    refine Integrable.of_bound (continuous_snd.sub continuous_fst).measurable.aestronglyMeasurable 2
      ((ae_iff.2 hρ_supp).mono fun p hp => ?_)
    rw [Real.norm_eq_abs]
    calc |p.2 - p.1| ≤ |p.2| + |p.1| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
          (by rw [abs_of_nonneg hp.2.1]; exact hp.2.2)
          (by rw [abs_of_nonneg hp.1.1]; exact hp.1.2)
      _ = 2 := by norm_num
  have h_ae_diff_meas : AEStronglyMeasurable (fun m => ∫ θ, (θ - m) ∂(κ m)) g₁ := by
    rw [← hρ_fst]
    exact hint_ρ_diff.1.integral_condKernel
  let diff_fn : ℝ → ℝ := fun m => clamp01 (meanOf (κ m)) - clamp01 m
  have hae_diff_eq : (fun m => ∫ θ, (θ - m) ∂(κ m)) =ᵐ[g₁] diff_fn := by
    filter_upwards [hκ_bel, hae_g₁] with m hm_bel hm_Icc
    haveI := hκ_prob m
    have hint_θ : Integrable (fun θ : ℝ => θ) (κ m) := by
      refine Integrable.of_bound continuous_id.measurable.aestronglyMeasurable 1
        ((ae_iff.2 hm_bel.2).mono fun θ hθ => by rw [Real.norm_of_nonneg hθ.1]; exact hθ.2)
    rw [integral_sub hint_θ (integrable_const m), integral_const, smul_eq_mul, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_mul]
    dsimp only [diff_fn]
    rw [clamp01_eq_of_mem (meanOf_mem_Icc hm_bel), clamp01_eq_of_mem hm_Icc]
    rfl
  have hdiff_aem : AEStronglyMeasurable diff_fn g₁ := h_ae_diff_meas.congr hae_diff_eq
  let h₀ : ℝ → ℝ := fun m => max (-1) (min 1 (hdiff_aem.mk diff_fn m))
  have hh₀_meas : Measurable h₀ :=
    measurable_const.max (measurable_const.min hdiff_aem.stronglyMeasurable_mk.measurable)
  have hh₀_ae : h₀ =ᵐ[g₁] diff_fn := by
    filter_upwards [hdiff_aem.ae_eq_mk] with m hm
    dsimp only [h₀]
    rw [← hm]
    have hbd1 : diff_fn m ≤ 1 := by
      dsimp only [diff_fn]
      have h1 := clamp01_mem_Icc (meanOf (κ m))
      have h2 := clamp01_mem_Icc m
      linarith [h1.2, h2.1]
    have hbd2 : -1 ≤ diff_fn m := by
      dsimp only [diff_fn]
      have h1 := clamp01_mem_Icc (meanOf (κ m))
      have h2 := clamp01_mem_Icc m
      linarith [h1.1, h2.2]
    rw [min_eq_right hbd1, max_eq_right hbd2]
  have hh₀_orth : ∀ ψ : C(Icc (0 : ℝ) 1, ℝ),
      ∫ m, (if hm : m ∈ Icc (0 : ℝ) 1 then h₀ m * ψ ⟨m, hm⟩ else 0) ∂g₁ = 0 := by
    intro ψ
    let I : Set ℝ := Icc (0 : ℝ) 1
    let G_test : ℝ × ℝ → ℝ := (I ×ˢ I).indicator
      (fun p => (p.2 - p.1) * ψ ⟨clamp01 p.1, clamp01_mem_Icc p.1⟩)
    have hG_meas : Measurable G_test :=
      (((continuous_snd.sub continuous_fst).mul
        (ψ.continuous.comp (continuous_clamp01.comp continuous_fst |>.subtype_mk
          fun p => clamp01_mem_Icc p.1))).measurable).indicator
        (measurableSet_Icc.prod measurableSet_Icc)
    have hψ_bdd : ∃ M : ℝ, ∀ x : I, |ψ x| ≤ M := by
      haveI : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
      obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, mem_univ _⟩
        ψ.continuous.abs.continuousOn
      exact ⟨|ψ x|, fun y => hx (mem_univ y)⟩
    obtain ⟨M, hM⟩ := hψ_bdd
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
    have hG_int : Integrable G_test ρ := by
      refine Integrable.of_bound hG_meas.aestronglyMeasurable (2 * M)
        ((ae_iff.2 hρ_supp).mono fun p hp => ?_)
      have hpI : p ∈ I ×ˢ I := hp
      dsimp only [G_test]
      rw [Set.indicator_of_mem hpI, Real.norm_eq_abs, abs_mul]
      have hd : |p.2 - p.1| ≤ 2 := by
        calc |p.2 - p.1| ≤ |p.2| + |p.1| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (by rw [abs_of_nonneg hp.2.1]; exact hp.2.2)
              (by rw [abs_of_nonneg hp.1.1]; exact hp.1.2)
          _ = 2 := by norm_num
      exact mul_le_mul hd (hM _) (abs_nonneg _) (by positivity)
    have h_cond := Measure.integral_condKernel (ρ := ρ) hG_int
    have h_rhs0 : ∫ p : ℝ × ℝ, G_test p ∂ρ = 0 := by
      have heq : G_test = fun p => if h : p ∈ I ×ˢ I then (p.2 - p.1) * ψ ⟨p.1, h.1⟩ else 0 := by
        ext p
        by_cases hp : p ∈ I ×ˢ I
        · simp only [G_test, Set.indicator_of_mem hp, dif_pos hp]
          exact congrArg ((p.2 - p.1) * ψ ·) (Subtype.ext (clamp01_eq_of_mem hp.1))
        · simp [G_test, Set.indicator_of_notMem hp, hp]
      rw [heq]
      exact hρ_mart ψ
    rw [h_rhs0, hρ_fst] at h_cond
    have h_congr : (fun m => ∫ θ, G_test (m, θ) ∂(κ m)) =ᵐ[g₁]
        (fun m => if hm : m ∈ I then h₀ m * ψ ⟨m, hm⟩ else 0) := by
      filter_upwards [hκ_bel, hae_g₁, hh₀_ae] with m hm_bel hm_I hm_h0
      haveI := hκ_prob m
      rw [dif_pos hm_I, hm_h0]
      have haeθ : ∀ᵐ θ ∂(κ m), θ ∈ I := ae_iff.2 hm_bel.2
      have heqθ : (fun θ => G_test (m, θ)) =ᵐ[κ m] fun θ => (θ - m) * ψ ⟨m, hm_I⟩ := by
        filter_upwards [haeθ] with θ hθ
        have hp : (m, θ) ∈ I ×ˢ I := ⟨hm_I, hθ⟩
        simp only [G_test, Set.indicator_of_mem hp]
        exact congrArg ((θ - m) * ψ ·) (Subtype.ext (clamp01_eq_of_mem hm_I))
      rw [integral_congr_ae heqθ, integral_mul_const]
      have hint_θ : Integrable (fun θ : ℝ => θ) (κ m) :=
        Integrable.of_bound continuous_id.measurable.aestronglyMeasurable 1
          (haeθ.mono fun θ hθ => by rw [Real.norm_of_nonneg hθ.1]; exact hθ.2)
      rw [integral_sub hint_θ (integrable_const m), integral_const, smul_eq_mul, measureReal_def,
        measure_univ, ENNReal.toReal_one, one_mul]
      dsimp only [diff_fn]
      rw [clamp01_eq_of_mem (meanOf_mem_Icc hm_bel), clamp01_eq_of_mem hm_I]
      rfl
    exact (integral_congr_ae h_congr).symm.trans h_cond
  -- Conclude `h₀ =ᵐ[g₁] 0` using positive/negative parts on `I := Icc 0 1`.
  have hh₀_zero : h₀ =ᵐ[g₁] fun _ => (0 : ℝ) := by
    let I : Set ℝ := Icc (0 : ℝ) 1
    letI : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
    let g₁I : Measure I := g₁.comap Subtype.val
    have hme : MeasurableEmbedding (Subtype.val : I → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hg₁I_map : g₁I.map Subtype.val = g₁ := by
      ext s hs
      rw [Measure.map_apply measurable_subtype_coe hs, hme.comap_apply g₁ (Subtype.val ⁻¹' s)]
      have himg : (Subtype.val : I → ℝ) '' ((Subtype.val : I → ℝ) ⁻¹' s) = s ∩ I := by
        ext x; simp [I, and_comm]
      rw [himg]
      have hdiff : g₁ (s \ I) = 0 := measure_mono_null (fun _ hx => hx.2) hg₁_supp
      have hsplit := measure_inter_add_diff s (t := I) measurableSet_Icc (μ := g₁)
      rw [hdiff, add_zero] at hsplit
      exact hsplit
    haveI : IsProbabilityMeasure g₁I := by
      refine ⟨?_⟩
      rw [hme.comap_apply g₁ Set.univ, Set.image_univ, Subtype.range_coe]
      have h1 : g₁ I + g₁ Iᶜ = g₁ univ := measure_add_measure_compl measurableSet_Icc
      rw [hg₁_supp, add_zero, measure_univ] at h1
      exact h1
    let f_pos : I → NNReal := fun x => ⟨max (h₀ x.1) 0, le_max_right _ _⟩
    let f_neg : I → NNReal := fun x => ⟨max (-h₀ x.1) 0, le_max_right _ _⟩
    have hf_pos_meas : Measurable f_pos :=
      ((hh₀_meas.comp measurable_subtype_coe).max measurable_const).subtype_mk
    have hf_neg_meas : Measurable f_neg :=
      (((hh₀_meas.comp measurable_subtype_coe).neg).max measurable_const).subtype_mk
    let ν_pos : Measure I := g₁I.withDensity (fun x => (f_pos x : ℝ≥0∞))
    let ν_neg : Measure I := g₁I.withDensity (fun x => (f_neg x : ℝ≥0∞))
    have hf_pos_bd : ∀ x : I, (f_pos x : ℝ) ≤ 1 := fun x => by
      dsimp only [f_pos]
      have hx : h₀ x.1 ≤ 1 := by
        dsimp only [h₀]
        have : -1 ≤ (1 : ℝ) := by norm_num
        exact max_le (by norm_num) (min_le_left _ _)
      exact max_le hx zero_le_one
    have hf_neg_bd : ∀ x : I, (f_neg x : ℝ) ≤ 1 := fun x => by
      dsimp only [f_neg]
      have hx : -h₀ x.1 ≤ 1 := by
        dsimp only [h₀]
        linarith [le_max_left (-1 : ℝ) (min 1 (hdiff_aem.mk diff_fn x.1))]
      exact max_le hx zero_le_one
    have hν_pos_fin : IsFiniteMeasure ν_pos := by
      refine ⟨?_⟩
      calc ν_pos univ = ∫⁻ x, (f_pos x : ℝ≥0∞) ∂g₁I := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂g₁I := lintegral_mono fun x => by
            simpa using ENNReal.coe_le_coe.2 (show f_pos x ≤ 1 from hf_pos_bd x)
        _ = 1 := by simp
        _ < ⊤ := ENNReal.one_lt_top
    have hν_neg_fin : IsFiniteMeasure ν_neg := by
      refine ⟨?_⟩
      calc ν_neg univ = ∫⁻ x, (f_neg x : ℝ≥0∞) ∂g₁I := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂g₁I := lintegral_mono fun x => by
            simpa using ENNReal.coe_le_coe.2 (show f_neg x ≤ 1 from hf_neg_bd x)
        _ = 1 := by simp
        _ < ⊤ := ENNReal.one_lt_top
    have hint_diff : ∀ ψ : C(I, ℝ), ∫ x : I, ψ x ∂ν_pos = ∫ x : I, ψ x ∂ν_neg := by
      intro ψ
      rw [integral_withDensity_eq_integral_smul hf_pos_meas,
          integral_withDensity_eq_integral_smul hf_neg_meas]
      have hint_pos : Integrable (fun x : I => f_pos x • ψ x) g₁I := by
        obtain ⟨x0, _, hx0⟩ := isCompact_univ.exists_isMaxOn ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, mem_univ _⟩
          ψ.continuous.abs.continuousOn
        refine Integrable.of_bound
          ((hf_pos_meas.coe_nnreal_real.mul ψ.continuous.measurable).aestronglyMeasurable.congr
            (Eventually.of_forall fun x => (NNReal.smul_def (f_pos x) (ψ x) ▸ smul_eq_mul _ _).symm))
          |ψ x0| (Eventually.of_forall fun x => ?_)
        rw [NNReal.smul_def, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
        calc (f_pos x : ℝ) * |ψ x| ≤ 1 * |ψ x| := mul_le_mul_of_nonneg_right (hf_pos_bd x) (abs_nonneg _)
          _ ≤ 1 * |ψ x0| := mul_le_mul_of_nonneg_left (hx0 (mem_univ x)) zero_le_one
          _ = |ψ x0| := one_mul _
      have hint_neg : Integrable (fun x : I => f_neg x • ψ x) g₁I := by
        obtain ⟨x0, _, hx0⟩ := isCompact_univ.exists_isMaxOn ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, mem_univ _⟩
          ψ.continuous.abs.continuousOn
        refine Integrable.of_bound
          ((hf_neg_meas.coe_nnreal_real.mul ψ.continuous.measurable).aestronglyMeasurable.congr
            (Eventually.of_forall fun x => (NNReal.smul_def (f_neg x) (ψ x) ▸ smul_eq_mul _ _).symm))
          |ψ x0| (Eventually.of_forall fun x => ?_)
        rw [NNReal.smul_def, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
        calc (f_neg x : ℝ) * |ψ x| ≤ 1 * |ψ x| := mul_le_mul_of_nonneg_right (hf_neg_bd x) (abs_nonneg _)
          _ ≤ 1 * |ψ x0| := mul_le_mul_of_nonneg_left (hx0 (mem_univ x)) zero_le_one
          _ = |ψ x0| := one_mul _
      rw [← sub_eq_zero, ← integral_sub hint_pos hint_neg]
      have heq_sub : (fun x : I => f_pos x • ψ x - f_neg x • ψ x) =
          fun x : I => h₀ x.1 * ψ x := by
        ext x
        rw [NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, ← sub_mul]
        change (max (h₀ x.1) 0 - max (-h₀ x.1) 0) * ψ x = h₀ x.1 * ψ x
        rw [max_zero_sub_eq_self]
      rw [heq_sub]
      let g_ext : ℝ → ℝ := I.indicator (fun m => h₀ m * ψ ⟨clamp01 m, clamp01_mem_Icc m⟩)
      have hg_ext_meas : Measurable g_ext :=
        (hh₀_meas.mul (ψ.continuous.comp (continuous_clamp01.subtype_mk clamp01_mem_Icc)).measurable).indicator
          measurableSet_Icc
      have hmap_int : ∫ m, g_ext m ∂g₁ = ∫ x : I, h₀ x.1 * ψ x ∂g₁I := by
        conv_lhs => rw [← hg₁I_map, integral_map measurable_subtype_coe.aemeasurable hg_ext_meas.aestronglyMeasurable]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [g_ext, Set.indicator_of_mem x.2]
        congr 2; ext; exact clamp01_eq_of_mem x.2
      rw [← hmap_int]
      have hg_ext_eq : g_ext = fun m => (if hm : m ∈ I then h₀ m * ψ ⟨m, hm⟩ else 0) := by
        ext m
        by_cases hm : m ∈ I
        · simp only [g_ext, Set.indicator_of_mem hm, dif_pos hm]
          congr 2; ext; exact clamp01_eq_of_mem hm
        · simp [g_ext, Set.indicator_of_notMem hm, dif_neg hm]
      rw [hg_ext_eq]
      exact hh₀_orth ψ
    have hmass_eq : ν_pos univ = ν_neg univ := by
      have h1 := hint_diff ⟨fun _ => 1, continuous_const⟩
      simp only [ContinuousMap.coe_mk, integral_const, smul_eq_mul, mul_one, measureReal_def] at h1
      exact (ENNReal.toReal_eq_toReal_iff' hν_pos_fin.measure_univ_lt_top.ne
        hν_neg_fin.measure_univ_lt_top.ne).1 h1
    have hν_eq : ν_pos = ν_neg := by
      by_cases h0 : ν_pos univ = 0
      · have h0' : ν_neg univ = 0 := hmass_eq ▸ h0
        rw [Measure.measure_univ_eq_zero.1 h0, Measure.measure_univ_eq_zero.1 h0']
      · let c : ℝ≥0∞ := (ν_pos univ)⁻¹
        have hcp_pos : IsProbabilityMeasure (c • ν_pos) :=
          ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0
            hν_pos_fin.measure_univ_lt_top.ne]⟩
        have hcp_neg : IsProbabilityMeasure (c • ν_neg) :=
          ⟨by rw [Measure.smul_apply, smul_eq_mul, ← hmass_eq, ENNReal.inv_mul_cancel h0
            hν_pos_fin.measure_univ_lt_top.ne]⟩
        let P_pos : ProbabilityMeasure I := ⟨c • ν_pos, hcp_pos⟩
        let P_neg : ProbabilityMeasure I := ⟨c • ν_neg, hcp_neg⟩
        have hP_eq : P_pos = P_neg := by
          have ht1 : Tendsto (fun _ : ℕ => P_pos) atTop (𝓝 P_pos) := tendsto_const_nhds
          have ht2 : Tendsto (fun _ : ℕ => P_pos) atTop (𝓝 P_neg) := by
            rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
            intro φ
            have h_int_eq : ∫ x : I, φ x ∂P_pos = ∫ x : I, φ x ∂P_neg := by
              change ∫ x : I, φ x ∂(c • ν_pos) = ∫ x : I, φ x ∂(c • ν_neg)
              rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
              change c.toReal * ∫ x : I, φ.toContinuousMap x ∂ν_pos =
                c.toReal * ∫ x : I, φ.toContinuousMap x ∂ν_neg
              rw [hint_diff φ.toContinuousMap]
            rw [h_int_eq]
            exact tendsto_const_nhds
          exact tendsto_nhds_unique ht1 ht2
        have hm_eq : c • ν_pos = c • ν_neg := congrArg (fun P : ProbabilityMeasure I => (P : Measure I)) hP_eq
        have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 hν_pos_fin.measure_univ_lt_top.ne
        have hctop : c ≠ ⊤ := ENNReal.inv_ne_top.2 h0
        have := congrArg (fun μ : Measure I => c⁻¹ • μ) hm_eq
        simpa [smul_smul, ENNReal.inv_mul_cancel hc0 hctop] using this
    -- Now extract `f_pos =ᵐ[g₁I] 0` and `f_neg =ᵐ[g₁I] 0`.
    let A : Set I := {x : I | 0 < (f_pos x : ℝ)}
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hf_pos_meas.coe_nnreal_real
    have hν_neg_A : ν_neg A = 0 := by
      rw [withDensity_apply _ hA_meas]
      refine setLIntegral_eq_zero hA_meas fun x hx => ?_
      change 0 < max (h₀ x.1) 0 at hx
      have hx_pos : 0 < h₀ x.1 := by
        by_contra hle
        rw [max_eq_right (not_lt.1 hle)] at hx
        exact lt_irrefl 0 hx
      simp [f_neg, max_eq_right (by linarith : -h₀ x.1 ≤ 0)]
      exact ENNReal.coe_zero
    have hν_pos_A : ν_pos A = 0 := hν_eq ▸ hν_neg_A
    have hae_posA : ∀ᵐ x ∂(g₁I.restrict A), (f_pos x : ℝ≥0∞) = 0 := by
      rw [withDensity_apply _ hA_meas] at hν_pos_A
      exact (lintegral_eq_zero_iff hf_pos_meas.coe_nnreal_ennreal).1 hν_pos_A
    have hae_pos : ∀ᵐ x ∂g₁I, (f_pos x : ℝ) = 0 := by
      filter_upwards [(ae_restrict_iff' hA_meas).1 hae_posA] with x hx
      by_cases hxA : x ∈ A
      · exact congrArg ((↑) : NNReal → ℝ) (ENNReal.coe_eq_zero.1 (hx hxA))
      · have hle : (f_pos x : ℝ) ≤ 0 := not_lt.1 hxA
        exact le_antisymm hle (NNReal.coe_nonneg _)
    have hae_neg : ∀ᵐ x ∂g₁I, (f_neg x : ℝ) = 0 := by
      have h1 := hint_diff ⟨fun _ => 1, continuous_const⟩
      simp only [ContinuousMap.coe_mk] at h1
      rw [integral_withDensity_eq_integral_smul hf_pos_meas,
          integral_withDensity_eq_integral_smul hf_neg_meas] at h1
      have hpos0 : ∫ x : I, (f_pos x : NNReal) • (1 : ℝ) ∂g₁I = 0 := by
        have heq : (fun x : I => (f_pos x : NNReal) • (1 : ℝ)) =ᵐ[g₁I] fun _ => (0 : ℝ) :=
          hae_pos.mono fun x hx => by simp [NNReal.smul_def, hx]
        rw [integral_congr_ae heq, integral_zero]
      rw [hpos0] at h1
      have hint_neg1 : Integrable (fun x : I => (f_neg x : ℝ)) g₁I :=
        Integrable.of_bound hf_neg_meas.coe_nnreal_real.aestronglyMeasurable 1
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]; exact hf_neg_bd x)
      have hneg0 : ∫ x : I, (f_neg x : ℝ) ∂g₁I = 0 := by
        simpa [NNReal.smul_def] using h1.symm
      exact (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x => NNReal.coe_nonneg _) hint_neg1).1 hneg0
    have hae_h0_I : ∀ᵐ x ∂g₁I, h₀ x.1 = 0 := by
      filter_upwards [hae_pos, hae_neg] with x h1 h2
      have h1' : max (h₀ x.1) 0 = 0 := h1
      have h2' : max (-h₀ x.1) 0 = 0 := h2
      linarith [max_zero_sub_eq_self (h₀ x.1)]
    have hae_h0_map : ∀ᵐ m ∂(g₁I.map Subtype.val), h₀ m = 0 := by
      rw [ae_iff]
      change (g₁I.map Subtype.val) (h₀ ⁻¹' {0})ᶜ = 0
      rw [Measure.map_apply measurable_subtype_coe (hh₀_meas (measurableSet_singleton 0)).compl]
      have hset : (Subtype.val ⁻¹' (h₀ ⁻¹' ({0} : Set ℝ))ᶜ : Set I) = {x : I | h₀ x.1 ≠ 0} := rfl
      rw [hset]
      exact ae_iff.1 hae_h0_I
    rwa [hg₁I_map] at hae_h0_map
  have hκ_mean : ∀ᵐ m ∂g₁, meanOf (κ m) = m := by
    filter_upwards [hκ_bel, hae_g₁, hh₀_ae, hh₀_zero] with m hm_bel hm_I hm_h0 hm_0
    have : diff_fn m = 0 := by rw [← hm_h0, hm_0]
    dsimp only [diff_fn] at this
    rw [clamp01_eq_of_mem (meanOf_mem_Icc hm_bel), clamp01_eq_of_mem hm_I, sub_eq_zero] at this
    exact this
  -- Define `f := g.map (fun p => (κ p.1, p.2))` and verify `InDeltaMu0B f` and `meanProj f = g`.
  let Φ : ℝ × ℝ → Measure ℝ × ℝ := fun p => (κ p.1, p.2)
  have hΦ_meas : Measurable Φ := ((ProbabilityTheory.Kernel.measurable κ).comp measurable_fst).prodMk
    measurable_snd
  let f : Measure (Measure ℝ × ℝ) := g.map Φ
  have hf_prob : IsProbabilityMeasure f := Measure.isProbabilityMeasure_map hΦ_meas.aemeasurable
  have hae_g_bel : ∀ᵐ p : ℝ × ℝ ∂g, isBel (κ p.1) :=
    ae_of_ae_map continuous_fst.aemeasurable hκ_bel
  have hae_g_mean : ∀ᵐ p : ℝ × ℝ ∂g, meanOf (κ p.1) = p.1 :=
    ae_of_ae_map continuous_fst.aemeasurable hκ_mean
  have hae_g_dm : ∀ᵐ p : ℝ × ℝ ∂g, p ∈ C.Dm := ae_iff.2 hg_dm
  have hf_supp : ∀ᵐ q : Measure ℝ × ℝ ∂f, IsBelief q.1 ∧ q.2 ∈ C.T := by
    have hset : MeasurableSet {q : Measure ℝ × ℝ | isBel q.1 ∧ q.2 ∈ C.T} :=
      (isBel_measurableSet.preimage measurable_fst).inter (measurableSet_Icc.preimage measurable_snd)
    have hae_isBel : ∀ᵐ q : Measure ℝ × ℝ ∂f, isBel q.1 ∧ q.2 ∈ C.T := by
      rw [MeasureTheory.ae_map_iff hΦ_meas.aemeasurable hset]
      filter_upwards [hae_g_bel, hae_g_dm] with p hp1 hp2
      exact ⟨hp1, hp2.2⟩
    exact hae_isBel.mono fun q hq => ⟨(isBelief_iff_isBel _).2 hq.1, hq.2⟩
  have hf_bary : ∀ B : Set ℝ, MeasurableSet B → ∫ q, q.1.real B ∂f = C.μ0.real B := by
    intro B hB
    have hmeas_q : Measurable (fun q : Measure ℝ × ℝ => q.1.real B) :=
      ((Measure.measurable_coe hB).ennreal_toReal).comp measurable_fst
    dsimp only [f]
    rw [integral_map hΦ_meas.aemeasurable hmeas_q.aestronglyMeasurable]
    have hmeas_m : Measurable (fun m : ℝ => (κ m).real B) :=
      (ProbabilityTheory.Kernel.measurable_coe κ hB).ennreal_toReal
    change ∫ p : ℝ × ℝ, (κ p.1).real B ∂g = _
    rw [← integral_map continuous_fst.aemeasurable hmeas_m.aestronglyMeasurable]
    change ∫ m : ℝ, (κ m B).toReal ∂g₁ = C.μ0.real B
    have hae_lt : ∀ᵐ m ∂g₁, κ m B < ⊤ :=
      Eventually.of_forall fun m => measure_lt_top _ _
    rw [← hρ_fst, integral_toReal (ProbabilityTheory.Kernel.measurable_coe κ hB).aemeasurable
      (by rwa [hρ_fst])]
    have hlint : ∫⁻ m, κ m B ∂ρ.fst = ρ (univ ×ˢ B) := by
      have h := Measure.setLIntegral_condKernel_eq_measure_prod (ρ := ρ) MeasurableSet.univ hB
      rwa [Measure.restrict_univ] at h
    have huniv : ρ (univ ×ˢ B) = ρ.snd B := by
      rw [Measure.snd, Measure.map_apply continuous_snd.measurable hB]
      congr 1; ext p; simp
    rw [hlint, huniv, hρ_snd, measureReal_def]
  have hf_meanProj : meanProj f = g := by
    dsimp only [meanProj, f]
    have hae_bel_f : ∀ᵐ q : Measure ℝ × ℝ ∂(g.map Φ), isBel q.1 :=
      hf_supp.mono fun q hq => (isBelief_iff_isBel _).1 hq.1
    have hae_clamp : (fun q : Measure ℝ × ℝ => (meanOf q.1, q.2)) =ᵐ[g.map Φ]
        fun q => (belEval clamp01 q.1, q.2) :=
      hae_bel_f.mono fun q hq => by simp [belEval, hq, meanOf_eq_integral_clamp01 hq]
    have hm_bel : Measurable (fun q : Measure ℝ × ℝ => (belEval clamp01 q.1, q.2)) :=
      ((measurable_belEval continuous_clamp01).comp measurable_fst).prodMk measurable_snd
    have hae_proj : AEMeasurable (fun q : Measure ℝ × ℝ => (meanOf q.1, q.2)) (g.map Φ) :=
      hm_bel.aemeasurable.congr hae_clamp.symm
    rw [AEMeasurable.map_map_of_aemeasurable hae_proj hΦ_meas.aemeasurable]
    have hae_id : ((fun q : Measure ℝ × ℝ => (meanOf q.1, q.2)) ∘ Φ) =ᵐ[g] id := by
      filter_upwards [hae_g_mean] with p hp
      simp only [Function.comp, Φ, id, hp]
    rw [Measure.map_congr hae_id, Measure.map_id]
  exact ⟨f, ⟨hf_prob, hf_supp, hf_bary⟩, hf_meanProj⟩


/-! ## Main Theorem (`solution`) -/

theorem solution (C : ContModel) (hT : 0 < C.Tbar) (hμ0 : IsProbabilityMeasure C.μ0)
    (hμ0s : C.μ0 (Icc 0 1)ᶜ = 0) :
    (∀ f : Measure (Measure ℝ × ℝ), C.InDeltaMu0B f →
      C.InDeltaMu0 (meanProj f) ∧ C.MPS (meanProj f)) ∧
    ∀ g : Measure (ℝ × ℝ), C.InDeltaMu0 g → C.MPS g →
      ∃ f : Measure (Measure ℝ × ℝ), C.InDeltaMu0B f ∧ meanProj f = g :=
  ⟨lemma_7_fw C hμ0 hμ0s, fun g hg hmps => lemma_7_bw C hμ0 hμ0s g hg hmps⟩
