-- Prove2me | solution 1 for OTSensitivity.Consist.eq_85
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:57:49.033448+00:00
-- url     : https://prove2.me/submissions/82d731e7-a524-44cd-b34f-ade49568b02d

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_37.hex_34.Def_OTSensitivity_Consist_Setting
import Definitions.hex_c6.hex_3a.Def_OTSensitivity_Consist_Estimation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OTSCT

/-- Absolute continuity of the integral: the tail integral `∫_{a ≥ n} a dν` of an integrable
nonnegative function tends to `0`. -/
lemma exists_tail_lt {𝒴 : Type*} [MeasurableSpace 𝒴] (ν : Measure 𝒴) (a : 𝒴 → ℝ≥0)
    (ha : Measurable a) (hfin : ∫⁻ y, (a y : ℝ≥0∞) ∂ν ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, ∫⁻ y in {y | (n : ℝ≥0) ≤ a y}, (a y : ℝ≥0∞) ∂ν < ε := by
  have hmeas : ∀ n : ℕ, MeasurableSet {y | (n : ℝ≥0) ≤ a y} :=
    fun n => measurableSet_le measurable_const ha
  have hlim : Tendsto (fun n : ℕ => ∫⁻ y, {y | (n : ℝ≥0) ≤ a y}.indicator
      (fun y => (a y : ℝ≥0∞)) y ∂ν) atTop (𝓝 (∫⁻ y, (0 : ℝ≥0∞) ∂ν)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun y => (a y : ℝ≥0∞))
      (fun n => (ha.coe_nnreal_ennreal.indicator (hmeas n))) (fun n => Eventually.of_forall
        fun y => Set.indicator_le_self _ _ y) hfin (Eventually.of_forall fun y => ?_)
    obtain ⟨m, hm⟩ := exists_nat_gt (a y)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have : y ∉ {y | (n : ℝ≥0) ≤ a y} := by
      simp only [Set.mem_ofPred_eq, not_le]
      exact hm.trans_le (by exact_mod_cast hn)
    rw [Set.indicator_of_notMem this]
  rw [lintegral_zero] at hlim
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  exact ⟨n, by rwa [lintegral_indicator (hmeas n)] at hn⟩

lemma tail_anti {𝒴 : Type*} [MeasurableSpace 𝒴] (ν : Measure 𝒴) (a : 𝒴 → ℝ≥0) {L L' : ℝ≥0}
    (h : L ≤ L') :
    ∫⁻ y in {y | L' ≤ a y}, (a y : ℝ≥0∞) ∂ν ≤ ∫⁻ y in {y | L ≤ a y}, (a y : ℝ≥0∞) ∂ν :=
  lintegral_mono_set fun y hy => le_trans h hy

end OTSCT


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OTSC85

/-- The cut-off `ψ_M(t) = min(t, 2M - t)` (truncated subtraction in `ℝ≥0`). -/
noncomputable def psi (M : ℝ≥0) (t : ℝ≥0) : ℝ≥0 := min t (2 * M - t)

lemma continuous_psi (M : ℝ≥0) : Continuous (psi M) :=
  continuous_id.min (continuous_const.sub continuous_id)

lemma psi_le (M t : ℝ≥0) : psi M t ≤ 2 * M := (min_le_right _ _).trans tsub_le_self

/-- (P1): `t·1_{t ≥ 2M} + ψ_M(t) ≤ t`. -/
lemma P1 (M t : ℝ≥0) :
    {s : ℝ≥0 | 2 * M ≤ s}.indicator (fun s => (s : ℝ≥0∞)) t + (psi M t : ℝ≥0∞) ≤ t := by
  by_cases h : 2 * M ≤ t
  · have : psi M t = 0 := by
      unfold psi; rw [tsub_eq_zero_of_le h, min_zero]
    rw [this, Set.indicator_of_mem (show t ∈ {s : ℝ≥0 | 2 * M ≤ s} from h)]; simp
  · rw [Set.indicator_of_notMem (show t ∉ {s : ℝ≥0 | 2 * M ≤ s} from h), zero_add]
    exact_mod_cast min_le_left _ _

/-- (P2): `t ≤ ψ_M(t) + t·1_{t ≥ M}`. -/
lemma P2 (M t : ℝ≥0) :
    (t : ℝ≥0∞) ≤ psi M t + {s : ℝ≥0 | M ≤ s}.indicator (fun s => (s : ℝ≥0∞)) t := by
  by_cases h : M ≤ t
  · rw [Set.indicator_of_mem (show t ∈ {s : ℝ≥0 | M ≤ s} from h)]; exact le_add_self
  · push Not at h
    rw [Set.indicator_of_notMem (show t ∉ {s : ℝ≥0 | M ≤ s} from not_le.2 h), add_zero]
    have : psi M t = t := by
      unfold psi
      refine min_eq_left ?_
      rw [le_tsub_iff_right (by linarith [h.le] : t ≤ 2 * M)]
      linarith
    rw [this]

end OTSC85

open OTSensitivity.Consist OTSC85 OTSCT in
theorem solution {𝒳 𝒴 : Type*}
    [TopologicalSpace 𝒳] [PolishSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (a₁ a₂ : 𝒴 → ℝ≥0) (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (πs : ℕ → ProbabilityMeasure (𝒳 × 𝒴)) (π : ProbabilityMeasure (𝒳 × 𝒴))
    (hπ : Tendsto πs atTop (𝓝 π))
    (h73 : MomentConvergence a₁ a₂ (fun N => (πs N : Measure (𝒳 × 𝒴))) (π : Measure (𝒳 × 𝒴)))
    (hfin : ∀ N, ∫⁻ y, ((a₁ y : ℝ≥0∞) + a₂ y) ∂(πs N : Measure (𝒳 × 𝒴)).snd < ⊤) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ L : ℝ≥0, 0 < L ∧ ∀ N,
      ∫⁻ y in {y | L ≤ a₁ y + a₂ y}, ((a₁ y : ℝ≥0∞) + a₂ y) ∂(πs N : Measure (𝒳 × 𝒴)).snd ≤ ε := by
  intro ε hε
  set a : 𝒴 → ℝ≥0 := fun y => a₁ y + a₂ y with ha_def
  have hac : Continuous a := ha₁.add ha₂
  have ham : Measurable a := hac.measurable
  have hcoe : ∀ y, ((a₁ y : ℝ≥0∞) + a₂ y) = (a y : ℝ≥0∞) := fun y => by simp [a]
  simp_rw [hcoe] at h73 hfin ⊢
  set νs : ℕ → Measure 𝒴 := fun N => (πs N : Measure (𝒳 × 𝒴)).snd
  set ν : Measure 𝒴 := (π : Measure (𝒳 × 𝒴)).snd
  obtain ⟨hI, hIfin⟩ := h73
  -- Step 1: choose `M` with a small tail for `ν`
  obtain ⟨n, hn⟩ := exists_tail_lt ν a ham hIfin.ne hε
  set M : ℝ≥0 := (n : ℝ≥0) + 1
  have hM0 : 0 < M := by positivity
  have hJ : ∫⁻ y in {y | M ≤ a y}, (a y : ℝ≥0∞) ∂ν < ε :=
    lt_of_le_of_lt (tail_anti ν a (by simp [M])) hn
  -- Step 2: convergence of `∫ ψ_M(a) dνₙ`
  let lift : (𝒳 × 𝒴) →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound
    ⟨fun z => psi M (a z.2), (continuous_psi M).comp (hac.comp continuous_snd)⟩ (2 * M)
    (by
      intro z w
      simp only [ContinuousMap.coe_mk]
      rw [NNReal.dist_eq]
      have h1 := psi_le M (a z.2)
      have h2 := psi_le M (a w.2)
      have h1' : ((psi M (a z.2) : ℝ≥0) : ℝ) ≤ ((2 * M : ℝ≥0) : ℝ) := by exact_mod_cast h1
      have h2' : ((psi M (a w.2) : ℝ≥0) : ℝ) ≤ ((2 * M : ℝ≥0) : ℝ) := by exact_mod_cast h2
      have := (psi M (a z.2)).2
      have := (psi M (a w.2)).2
      rw [abs_le]; constructor <;> linarith)
  have hpm : Measurable fun y => (psi M (a y) : ℝ≥0∞) :=
    ((continuous_psi M).comp hac).measurable.coe_nnreal_ennreal
  have hP : Tendsto (fun N => ∫⁻ y, (psi M (a y) : ℝ≥0∞) ∂(νs N)) atTop
      (𝓝 (∫⁻ y, (psi M (a y) : ℝ≥0∞) ∂ν)) := by
    have := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hπ) lift
    simp only [νs, ν, Measure.snd, lintegral_map hpm measurable_snd]
    exact this
  -- Step 3: the difference `∫ a dνₙ - ∫ ψ_M(a) dνₙ` converges to something `< ε`
  have hPle : ∫⁻ y, (psi M (a y) : ℝ≥0∞) ∂ν ≠ ⊤ := by
    refine ne_top_of_le_ne_top hIfin.ne (lintegral_mono fun y => ?_)
    exact ENNReal.coe_le_coe.2 (min_le_left _ _)
  have hD := ENNReal.Tendsto.sub hI hP (Or.inl hIfin.ne)
  have hDlim : ∫⁻ y, (a y : ℝ≥0∞) ∂ν - ∫⁻ y, (psi M (a y) : ℝ≥0∞) ∂ν < ε := by
    refine lt_of_le_of_lt ?_ hJ
    rw [tsub_le_iff_left, ← lintegral_indicator (measurableSet_le measurable_const ham),
      ← lintegral_add_left hpm]
    refine lintegral_mono fun y => ?_
    have := P2 M (a y)
    simp only [Set.indicator, Set.mem_ofPred_eq] at this ⊢
    exact this
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((tendsto_order.1 hD).2 ε hDlim)
  have hlarge : ∀ N, N0 ≤ N →
      ∫⁻ y in {y | 2 * M ≤ a y}, (a y : ℝ≥0∞) ∂(νs N) ≤ ε := by
    intro N hN
    refine le_trans ?_ (hN0 N hN).le
    have hPfin : ∫⁻ y, (psi M (a y) : ℝ≥0∞) ∂(νs N) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _y, ((2 * M : ℝ≥0) : ℝ≥0∞) ∂(νs N)) ?_
        (lintegral_mono fun y => ENNReal.coe_le_coe.2 (psi_le M (a y)))
      have : IsProbabilityMeasure (νs N) := by simp only [νs]; infer_instance
      rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.coe_ne_top
    refine ENNReal.le_sub_of_add_le_right hPfin ?_
    rw [← lintegral_indicator (measurableSet_le measurable_const ham),
      ← lintegral_add_left ((ham.coe_nnreal_ennreal).indicator
        (measurableSet_le measurable_const ham))]
    refine lintegral_mono fun y => ?_
    have := P1 M (a y)
    simp only [Set.indicator, Set.mem_ofPred_eq] at this ⊢
    exact this
  -- Step 4: finitely many small `N`
  have hsmall : ∀ N, ∃ m : ℕ, ∫⁻ y in {y | (m : ℝ≥0) ≤ a y}, (a y : ℝ≥0∞) ∂(νs N) < ε :=
    fun N => exists_tail_lt (νs N) a ham (hfin N).ne hε
  choose m hm using hsmall
  refine ⟨2 * M + ∑ N ∈ Finset.range N0, (m N : ℝ≥0), by positivity, fun N => ?_⟩
  by_cases hN : N0 ≤ N
  · exact le_trans (tail_anti _ a le_self_add) (hlarge N hN)
  · push Not at hN
    refine le_trans (tail_anti _ a ?_) (hm N).le
    calc (m N : ℝ≥0) ≤ ∑ N ∈ Finset.range N0, (m N : ℝ≥0) :=
          Finset.single_le_sum (f := fun N => (m N : ℝ≥0)) (fun _ _ => zero_le)
            (Finset.mem_range.2 hN)
      _ ≤ _ := le_add_self
