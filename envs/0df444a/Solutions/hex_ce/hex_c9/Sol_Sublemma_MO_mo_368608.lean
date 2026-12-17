-- Prove2me | solution 1 for Sublemma.MO.mo_368608
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:25.853431+00:00
-- url     : https://prove2.me/submissions/6d202331-602e-41b2-ae73-f2ee5135cb51

import Mathlib
import Definitions.hex_d5.hex_2b.Def_Sublemma_Rem_mo_368608

set_option autoImplicit false

open Problem
open MeasureTheory Set Function Topology

open MeasureTheory Set Function Topology
open scoped ENNReal BigOperators

namespace Problem

private lemma noAtoms_of_infinite_minimal
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Infinite X] {T : X → X} (hmin : ∀ x, DenseRange fun n : ℕ => T^[n] x)
    {μ : Measure X} [IsProbabilityMeasure μ] (hmp : MeasurePreserving T μ μ) :
    NullSingletonClass μ := by
  refine ⟨fun x => ?_⟩
  by_contra hne
  have hpos : 0 < μ {x} := pos_iff_ne_zero.mpr hne
  have htop : μ {x} ≠ ⊤ := measure_ne_top μ {x}
  have hrpos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hne htop
  let F : Set X := {y | μ {x} ≤ μ {y}}
  have hF_fin : F.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (μ {x}).toReal)
    obtain ⟨s, hsF, hscard⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have hsum : ∑ y ∈ s, μ {y} = μ (s : Set X) := by
      have hdisj : Set.PairwiseDisjoint (s : Set X) (fun y : X => ({y} : Set X)) := by
        intro a _ b _ hab
        exact Set.disjoint_singleton.mpr hab
      rw [← measure_biUnion_finset hdisj (fun y _ => MeasurableSet.singleton y)]
      congr 1
      ext y
      simp
    have hle1 : (n : ℝ≥0∞) * μ {x} ≤ 1 := by
      calc
        (n : ℝ≥0∞) * μ {x} = ∑ _y ∈ s, μ {x} := by rw [Finset.sum_const, nsmul_eq_mul, hscard]
        _ ≤ ∑ y ∈ s, μ {y} := Finset.sum_le_sum fun y hy => hsF hy
        _ = μ (s : Set X) := hsum
        _ ≤ μ univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have hle2 : (n : ℝ) * (μ {x}).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top hle1
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h
      exact h
    have hgt : 1 < (n : ℝ) * (μ {x}).toReal := by
      have := (div_lt_iff₀ hrpos).mp hn
      linarith
    linarith
  have hF_closed : IsClosed F := hF_fin.isClosed
  have hF_orb : range (fun n : ℕ => T^[n] x) ⊆ F := by
    rintro _ ⟨n, rfl⟩
    change μ {x} ≤ μ {T^[n] x}
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ih.trans ?_
      have hsub : ({T^[n] x} : Set X) ⊆ T ⁻¹' {T (T^[n] x)} := by
        intro z hz
        simp only [mem_singleton_iff] at hz
        simp [hz]
      calc
        μ {T^[n] x} ≤ μ (T ⁻¹' {T (T^[n] x)}) := measure_mono hsub
        _ = μ {T (T^[n] x)} :=
          hmp.measure_preimage (MeasurableSet.singleton _).nullMeasurableSet
  have huniv : (univ : Set X) ⊆ F := by
    rw [← (hmin x).closure_eq]
    exact closure_minimal hF_orb hF_closed
  have : Finite X := Set.finite_univ_iff.mp (hF_fin.subset huniv)
  exact _root_.not_finite X

private def perturbedMetric {X : Type*} [MetricSpace X] (g : C(X, ℝ)) : MetricSpace X :=
  MetricSpace.ofDistTopology
    (fun x y => dist x y + |g x - g y|)
    (fun x => by simp)
    (fun x y => by rw [dist_comm, abs_sub_comm])
    (fun x y z => by
      have h1 := dist_triangle x y z
      have h2 := abs_sub_le (g x) (g y) (g z)
      linarith)
    (fun s => by
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        refine ⟨ε, hε, fun y hy => hball ?_⟩
        rw [Metric.mem_ball, dist_comm]
        have habs : 0 ≤ |g x - g y| := abs_nonneg _
        linarith
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        obtain ⟨δ, hδ, hcont⟩ :=
          Metric.continuousAt_iff.mp g.continuous.continuousAt (ε / 2) (half_pos hε)
        refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, fun y hy => ?_⟩
        rw [Metric.mem_ball] at hy
        have h1 : dist x y < ε / 2 := by
          rw [dist_comm]
          exact lt_of_lt_of_le hy (min_le_left _ _)
        have h2 : |g x - g y| < ε / 2 := by
          rw [abs_sub_comm]
          simpa [Real.dist_eq] using hcont (lt_of_lt_of_le hy (min_le_right _ _))
        exact hball y (by linarith))
    (fun {x y} h => by
      have h1 : 0 ≤ dist x y := dist_nonneg
      have h2 : 0 ≤ |g x - g y| := abs_nonneg _
      exact dist_eq_zero.mp (by linarith))

private lemma perturbedMetric_top {X : Type*} [MetricSpace X] (g : C(X, ℝ)) :
    (perturbedMetric g).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) := rfl

private lemma frontier_ball_perturbedMetric_subset
    {X : Type*} [MetricSpace X] (p : X) (g : C(X, ℝ))
    (hgp : g p = 0) (hg0 : ∀ x, 0 ≤ g x) (r : ℝ) :
    frontier (@Metric.ball X (perturbedMetric g).toPseudoMetricSpace p r) ⊆
      {x | dist p x + g x = r} := by
  have hsub := @Metric.frontier_ball_subset_sphere X (perturbedMetric g).toPseudoMetricSpace p r
  intro x hx
  have hxs : x ∈ @Metric.sphere X (perturbedMetric g).toPseudoMetricSpace p r := hsub hx
  change dist x p + |g x - g p| = r at hxs
  rw [dist_comm, hgp, sub_zero, abs_of_nonneg (hg0 x)] at hxs
  exact hxs

private lemma measure_pi_hyperplane_eq_zero {M : ℕ}
    (a : Fin (M + 1) → ℝ) (j₀ : Fin (M + 1)) (ha : a j₀ ≠ 0) (b : ℝ) :
    Measure.pi (fun _ : Fin (M + 1) => volume.restrict (Icc (0 : ℝ) 1))
      {t : Fin (M + 1) → ℝ | b + ∑ j : Fin (M + 1), a j * t j = 0} = 0 := by
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₀ := by
    constructor
    simp [μ₀, Real.volume_Icc]
  let ν : Measure (Fin (M + 1) → ℝ) := Measure.pi (fun _ => μ₀)
  let ν' : Measure (Fin M → ℝ) := Measure.pi (fun _ => μ₀)
  let e : (Fin (M + 1) → ℝ) ≃ᵐ ℝ × (Fin M → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) j₀
  have hmp : MeasurePreserving e ν (μ₀.prod ν') :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => μ₀) j₀
  let S : Set (Fin (M + 1) → ℝ) := {t | b + ∑ j : Fin (M + 1), a j * t j = 0}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun t : Fin (M + 1) → ℝ => b + ∑ j : Fin (M + 1), a j * t j) := by
      fun_prop
    exact isClosed_eq hcont continuous_const |>.measurableSet
  have hS_eq : S = e ⁻¹' (e.symm ⁻¹' S) := by
    ext t
    simp
  have hνS : ν S = (μ₀.prod ν') (e.symm ⁻¹' S) := by
    conv_lhs => rw [hS_eq]
    exact hmp.measure_preimage (e.symm.measurable hS_meas).nullMeasurableSet
  change ν S = 0
  rw [hνS, Measure.prod_apply_symm (e.symm.measurable hS_meas)]
  have hzero : ∀ u : Fin M → ℝ, μ₀ ((fun s => (s, u)) ⁻¹' (e.symm ⁻¹' S)) = 0 := by
    intro u
    let c : ℝ := -(b + ∑ k : Fin M, a (j₀.succAbove k) * u k) / a j₀
    have hsub : ((fun s => (s, u)) ⁻¹' (e.symm ⁻¹' S)) ⊆ {c} := by
      intro s hs
      change b + ∑ j : Fin (M + 1), a j * (e.symm (s, u)) j = 0 at hs
      have hsum :
          ∑ j : Fin (M + 1), a j * (e.symm (s, u)) j =
            a j₀ * s + ∑ k : Fin M, a (j₀.succAbove k) * u k := by
        rw [Fin.sum_univ_succAbove _ j₀]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hsum] at hs
      simp only [mem_singleton_iff, c]
      exact eq_div_of_mul_eq ha (by linarith)
    refine measure_mono_null hsub ?_
    have hle : μ₀ {c} ≤ volume {c} := Measure.restrict_apply_le _ _
    rw [Real.volume_singleton] at hle
    exact nonpos_iff_eq_zero.mp hle
  simp [hzero]

private def ESet {X : Type*} [MetricSpace X] (p : X) : Set C(X, ℝ) :=
  {g : C(X, ℝ) | g p = 0 ∧ ∀ x, 0 ≤ g x}

private lemma isClosed_ESet {X : Type*} [MetricSpace X] [CompactSpace X] (p : X) :
    IsClosed (ESet p) := by
  have heval : ∀ x : X, Continuous (fun g : C(X, ℝ) => g x) := fun x =>
    Metric.continuous_iff.mpr fun g ε hε =>
      ⟨ε, hε, fun g' hg' => lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hg'⟩
  have h1 : IsClosed {g : C(X, ℝ) | g p = 0} :=
    isClosed_eq (heval p) continuous_const
  have h2 : IsClosed {g : C(X, ℝ) | ∀ x, 0 ≤ g x} := by
    rw [show {g : C(X, ℝ) | ∀ x, 0 ≤ g x} = ⋂ x : X, {g : C(X, ℝ) | 0 ≤ g x} by
      ext g; simp]
    exact isClosed_iInter fun x => isClosed_le continuous_const (heval x)
  exact h1.inter h2

private def USet {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (m : ℕ) : Set (ESet p) :=
  {g : ESet p | ∀ r : ℝ, μ {x | dist p x + g.val x = r} < ((m : ℝ≥0∞) + 1)⁻¹}

private lemma isOpen_USet {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : X) (m : ℕ) : IsOpen (USet μ p m) := by
  rw [Metric.isOpen_iff]
  intro g hg
  let h : X → ℝ := fun x => dist p x + g.val x
  have hh_cont : Continuous h := (continuous_const.dist continuous_id).add g.val.continuous
  let ε₀ : ℝ≥0∞ := ((m : ℝ≥0∞) + 1)⁻¹
  have hε₀_pos : 0 < ε₀ := ENNReal.inv_pos.mpr (by simp)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, h x ≤ R := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh_cont.continuousOn
    exact ⟨h x₀, fun x => hx₀ (mem_univ x)⟩
  have hR_nonneg : 0 ≤ R := by
    have hp : 0 ≤ h p := by simp [h, g.prop.1]
    exact hp.trans (hR p)
  have hδr : ∀ r : ℝ, ∃ δ > 0, μ (h ⁻¹' Icc (r - δ) (r + δ)) < ε₀ := by
    intro r
    let A : ℕ → Set X := fun k => h ⁻¹' Icc (r - 1 / ((k : ℝ) + 1)) (r + 1 / ((k : ℝ) + 1))
    have hA_anti : Antitone A := by
      intro i j hij x hx
      have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hA_meas : ∀ k, NullMeasurableSet (A k) μ := fun k =>
      (isClosed_Icc.preimage hh_cont).measurableSet.nullMeasurableSet
    have hA_inter : (⋂ k : ℕ, A k) = {x | h x = r} := by
      ext x
      simp only [mem_iInter, A, mem_preimage, mem_Icc, mem_ofPred_eq]
      constructor
      · intro hx
        by_contra hne
        have hpos : 0 < |h x - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        have hkx := hx k
        have : |h x - r| ≤ 1 / ((k : ℝ) + 1) := abs_le.mpr ⟨by linarith [hkx.1], by linarith [hkx.2]⟩
        linarith
      · intro hx k
        have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨by linarith, by linarith⟩
    have htend : Filter.Tendsto (fun k => μ (A k)) Filter.atTop (𝓝 (μ {x | h x = r})) := by
      rw [← hA_inter]
      exact tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top μ (A 0)⟩
    have hlt : μ {x | h x = r} < ε₀ := hg r
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hlt)).exists
    exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
  choose δr hδr_pos hδr_lt using hδr
  have hcov : Icc (-1 : ℝ) (R + 1) ⊆ ⋃ r : ℝ, Ioo (r - δr r / 2) (r + δr r / 2) := by
    intro r _
    refine mem_iUnion.mpr ⟨r, ?_, ?_⟩ <;> linarith [hδr_pos r]
  obtain ⟨s, hs_cov⟩ :=
    isCompact_Icc.elim_finite_subcover
      (fun r : ℝ => Ioo (r - δr r / 2) (r + δr r / 2)) (fun _ => isOpen_Ioo) hcov
  have hs_ne : s.Nonempty := by
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) (R + 1) := ⟨by linarith, by linarith⟩
    obtain ⟨r, hr, _⟩ := mem_iUnion₂.mp (hs_cov h0)
    exact ⟨r, hr⟩
  let δ : ℝ := min (1 / 2) (s.inf' hs_ne fun r => δr r / 2)
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) ?_
    rw [Finset.lt_inf'_iff]
    intro r _
    exact half_pos (hδr_pos r)
  refine ⟨δ, hδ_pos, fun g' hg' r' => ?_⟩
  have hdist : ∀ x, |g'.val x - g.val x| < δ := by
    intro x
    have h1 : dist (g'.val x) (g.val x) ≤ dist g'.val g.val := ContinuousMap.dist_apply_le_dist x
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 hg'
  by_cases hr' : r' ∈ Icc (-1 : ℝ) (R + 1)
  · obtain ⟨r, hrs, hr_mem⟩ := mem_iUnion₂.mp (hs_cov hr')
    have hδ_le : δ ≤ δr r / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hrs)
    have hsub : {x | dist p x + g'.val x = r'} ⊆ h ⁻¹' Icc (r - δr r) (r + δr r) := by
      intro x hx
      simp only [mem_ofPred_eq] at hx
      have hgx := hdist x
      have hdiff : |h x - r'| < δ := by
        have : h x - r' = g.val x - g'.val x := by
          dsimp [h]
          linarith
        rw [this, abs_sub_comm]
        exact hgx
      have h1 := (abs_lt.mp hdiff).1
      have h2 := (abs_lt.mp hdiff).2
      exact ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
    exact (measure_mono hsub).trans_lt (hδr_lt r)
  · have hempty : {x | dist p x + g'.val x = r'} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hx
      have hgx := hdist x
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      have hh0 : 0 ≤ h x := add_nonneg dist_nonneg (g.prop.2 x)
      have hhR : h x ≤ R := hR x
      have h1 : -(1 / 2 : ℝ) < g'.val x - g.val x := by linarith [(abs_lt.mp hgx).1]
      have h2 : g'.val x - g.val x < 1 / 2 := by linarith [(abs_lt.mp hgx).2]
      apply hr'
      exact ⟨by dsimp [h] at hh0; linarith, by dsimp [h] at hhR; linarith⟩
    rw [hempty, measure_empty]
    exact hε₀_pos

private lemma exists_small_ball_bound {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ η > 0, ∃ M < c, ∀ x : X, μ (Metric.ball x (4 * η)) ≤ M := by
  have hrx : ∀ x : X, ∃ r > 0, μ (Metric.ball x r) < c := by
    intro x
    let A : ℕ → Set X := fun k => Metric.closedBall x (1 / ((k : ℝ) + 1))
    have hA_anti : Antitone A := by
      intro i j hij
      exact Metric.closedBall_subset_closedBall
        (one_div_le_one_div_of_le (by positivity) (by gcongr))
    have hA_meas : ∀ k, NullMeasurableSet (A k) μ := fun k =>
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
    have hA_inter : (⋂ k : ℕ, A k) = {x} := by
      ext y
      simp only [mem_iInter, A, Metric.mem_closedBall, mem_singleton_iff]
      constructor
      · intro hy
        by_contra hne
        have hpos : 0 < dist y x := dist_pos.mpr hne
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        linarith [hy k]
      · rintro rfl k
        simp only [dist_self]
        positivity
    have htend : Filter.Tendsto (fun k => μ (A k)) Filter.atTop (𝓝 (μ {x})) := by
      rw [← hA_inter]
      exact tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top μ (A 0)⟩
    rw [measure_singleton] at htend
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hc)).exists
    exact ⟨1 / ((k : ℝ) + 1), by positivity, (measure_mono Metric.ball_subset_closedBall).trans_lt hk⟩
  choose rx hrx_pos hrx_lt using hrx
  have hcov : (univ : Set X) ⊆ ⋃ x : X, Metric.ball x (rx x / 2) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hrx_pos x))⟩
  obtain ⟨s, hs_cov⟩ :=
    isCompact_univ.elim_finite_subcover (fun x : X => Metric.ball x (rx x / 2))
      (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x₀))
    exact ⟨x, hx⟩
  let η : ℝ := (s.inf' hs_ne fun x => rx x / 2) / 4
  have hη_pos : 0 < η := by
    dsimp [η]
    apply div_pos _ (by norm_num)
    rw [Finset.lt_inf'_iff]
    intro x _
    exact half_pos (hrx_pos x)
  let M : ℝ≥0∞ := s.sup' hs_ne fun x => μ (Metric.ball x (rx x))
  have hM_lt : M < c := by
    rw [Finset.sup'_lt_iff]
    intro x _
    exact hrx_lt x
  refine ⟨η, hη_pos, M, hM_lt, fun y => ?_⟩
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hs_cov (mem_univ y))
  have h4η : 4 * η ≤ rx x / 2 := by
    dsimp [η]
    have hle := Finset.inf'_le (f := fun z => rx z / 2) hxs
    linarith
  have hsub : Metric.ball y (4 * η) ⊆ Metric.ball x (rx x) := by
    intro z hz
    rw [Metric.mem_ball] at hz hyx ⊢
    calc
      dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ < 4 * η + rx x / 2 := add_lt_add hz hyx
      _ ≤ rx x / 2 + rx x / 2 := by linarith
      _ = rx x := add_halves _
  exact (measure_mono hsub).trans (Finset.le_sup' (f := fun z => μ (Metric.ball z (rx z))) hxs)

private lemma dense_USet {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (p : X) (m : ℕ) : Dense (USet μ p m) := by
  rw [Metric.dense_iff]
  intro g₀ ε hε
  let c : ℝ≥0∞ := ((m : ℝ≥0∞) + 1)⁻¹
  let c₂ : ℝ≥0∞ := c ^ 2
  have hc_pos : 0 < c := ENNReal.inv_pos.mpr (by simp)
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₂_le : c₂ ≤ 1 := by
    have hc_le : c ≤ 1 := ENNReal.inv_le_one.mpr (by simp)
    simpa [c₂, sq] using mul_le_mul' hc_le hc_le
  obtain ⟨η, hη_pos, M, hM_lt, hball_le⟩ := exists_small_ball_bound μ hc₂_pos
  let K : Set X := (Metric.ball p (2 * η))ᶜ
  have hK_compact : IsCompact K := Metric.isOpen_ball.isClosed_compl.isCompact
  have hK_ne : K.Nonempty := by
    by_contra hK_empty
    rw [Set.not_nonempty_iff_eq_empty] at hK_empty
    have huniv : Metric.ball p (4 * η) = univ := by
      ext x
      simp only [mem_univ, iff_true, Metric.mem_ball]
      have hx : x ∈ Metric.ball p (2 * η) := by
        by_contra hnot
        have : x ∈ K := hnot
        rw [hK_empty] at this
        exact this
      rw [Metric.mem_ball] at hx
      linarith
    have h1 : (1 : ℝ≥0∞) ≤ M := by
      rw [← measure_univ (μ := μ), ← huniv]
      exact hball_le p
    exact not_lt_of_ge (hc₂_le.trans h1) hM_lt
  have hcov : K ⊆ ⋃ x : K, Metric.ball x.val η := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hη_pos⟩
  obtain ⟨s, hs_cov⟩ :=
    hK_compact.elim_finite_subcover (fun x : K => Metric.ball x.val η)
      (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hs_cov hx₀)
    exact ⟨x, hx⟩
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, s.card = N0 + 1 := Nat.exists_eq_succ_of_ne_zero hs_ne.card_pos.ne'
  let eFin : Fin (N0 + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hN0])).symm
  let ctr : Fin (N0 + 1) → X := fun j => (eFin j).val.val
  have hctr_K : ∀ j, 2 * η ≤ dist (ctr j) p := by
    intro j
    have hmem : ctr j ∈ K := (eFin j).val.prop
    simpa [K, Metric.mem_ball] using hmem
  have hctr_cov : ∀ x ∈ K, ∃ j : Fin (N0 + 1), dist x (ctr j) < η := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs_cov hx)
    refine ⟨eFin.symm ⟨y, hy⟩, ?_⟩
    simpa [ctr, Metric.mem_ball] using hxy
  let φ : Fin (N0 + 1) → C(X, ℝ) := fun j =>
    ⟨fun x => max 0 (1 - dist x (ctr j) / (2 * η)), by fun_prop⟩
  have hφ_nonneg : ∀ j x, 0 ≤ φ j x := fun j x => le_max_left _ _
  have hφ_le_one : ∀ j x, φ j x ≤ 1 := by
    intro j x
    refine max_le (by norm_num) ?_
    have : 0 ≤ dist x (ctr j) / (2 * η) := div_nonneg dist_nonneg (by linarith)
    linarith
  have hφ_p : ∀ j, φ j p = 0 := by
    intro j
    change max 0 (1 - dist p (ctr j) / (2 * η)) = 0
    refine max_eq_left ?_
    have h1 : 2 * η ≤ dist p (ctr j) := by rw [dist_comm]; exact hctr_K j
    have h2 : 1 ≤ dist p (ctr j) / (2 * η) := (one_le_div (by linarith)).mpr h1
    linarith
  have hφ_sep : ∀ x y : X, 4 * η ≤ dist x y → ∃ j : Fin (N0 + 1), φ j x ≠ φ j y := by
    intro x y hxy
    have hmem : x ∈ K ∨ y ∈ K := by
      by_contra hneither
      push Not at hneither
      have hx : dist x p < 2 * η := by simpa [K, Metric.mem_ball] using hneither.1
      have hy : dist y p < 2 * η := by simpa [K, Metric.mem_ball] using hneither.2
      have htri : dist x y ≤ dist x p + dist p y := dist_triangle x p y
      rw [dist_comm p y] at htri
      linarith
    rcases hmem with hxK | hyK
    · obtain ⟨j, hj⟩ := hctr_cov x hxK
      refine ⟨j, ?_⟩
      have hpos : 0 < φ j x := by
        change 0 < max 0 (1 - dist x (ctr j) / (2 * η))
        refine lt_of_lt_of_le ?_ (le_max_right _ _)
        have : dist x (ctr j) / (2 * η) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hzero : φ j y = 0 := by
        change max 0 (1 - dist y (ctr j) / (2 * η)) = 0
        refine max_eq_left ?_
        have htri : dist x y ≤ dist x (ctr j) + dist (ctr j) y := dist_triangle x (ctr j) y
        rw [dist_comm (ctr j) y] at htri
        have h1 : 2 * η ≤ dist y (ctr j) := by linarith
        have h2 : 1 ≤ dist y (ctr j) / (2 * η) := (one_le_div (by linarith)).mpr h1
        linarith
      linarith
    · obtain ⟨j, hj⟩ := hctr_cov y hyK
      refine ⟨j, ?_⟩
      have hpos : 0 < φ j y := by
        change 0 < max 0 (1 - dist y (ctr j) / (2 * η))
        refine lt_of_lt_of_le ?_ (le_max_right _ _)
        have : dist y (ctr j) / (2 * η) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hzero : φ j x = 0 := by
        change max 0 (1 - dist x (ctr j) / (2 * η)) = 0
        refine max_eq_left ?_
        have htri : dist x y ≤ dist x (ctr j) + dist (ctr j) y := dist_triangle x (ctr j) y
        rw [dist_comm (ctr j) y] at htri
        have h1 : 2 * η ≤ dist x (ctr j) := by linarith
        have h2 : 1 ≤ dist x (ctr j) / (2 * η) := (one_le_div (by linarith)).mpr h1
        linarith
      linarith
  let δ : ℝ := ε / (2 * ((N0 + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let h₀ : X → ℝ := fun x => dist p x + g₀.val x
  have hh₀_cont : Continuous h₀ := (continuous_const.dist continuous_id).add g₀.val.continuous
  let H : (Fin (N0 + 1) → ℝ) → X → ℝ := fun t x =>
    h₀ x + ∑ j : Fin (N0 + 1), (δ * t j) * φ j x
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₀ := by
    constructor
    simp [μ₀, Real.volume_Icc]
  let ν : Measure (Fin (N0 + 1) → ℝ) := Measure.pi (fun _ => μ₀)
  let S : Set ((X × X) × (Fin (N0 + 1) → ℝ)) := {q | H q.2 q.1.1 = H q.2 q.1.2}
  have hS_meas : MeasurableSet S := by
    have hH_cont : Continuous (fun q : (X × X) × (Fin (N0 + 1) → ℝ) => H q.2 q.1.1) := by
      dsimp [H]
      refine (hh₀_cont.comp (continuous_fst.comp continuous_fst)).add ?_
      refine continuous_finsetSum _ fun j _ => ?_
      exact ((continuous_const.mul ((continuous_apply j).comp continuous_snd)).mul
        ((φ j).continuous.comp (continuous_fst.comp continuous_fst)))
    have hH_cont2 : Continuous (fun q : (X × X) × (Fin (N0 + 1) → ℝ) => H q.2 q.1.2) := by
      dsimp [H]
      refine (hh₀_cont.comp (continuous_snd.comp continuous_fst)).add ?_
      refine continuous_finsetSum _ fun j _ => ?_
      exact ((continuous_const.mul ((continuous_apply j).comp continuous_snd)).mul
        ((φ j).continuous.comp (continuous_snd.comp continuous_fst)))
    exact (isClosed_eq hH_cont hH_cont2).measurableSet
  let F : (X × X) → (Fin (N0 + 1) → ℝ) → ℝ≥0∞ := fun q t => S.indicator 1 (q, t)
  have hF_meas : Measurable (Function.uncurry F) :=
    measurable_const.indicator hS_meas
  have hswap :
      (∫⁻ t, (∫⁻ q, F q t ∂(μ.prod μ)) ∂ν) = ∫⁻ q, (∫⁻ t, F q t ∂ν) ∂(μ.prod μ) :=
    (lintegral_lintegral_swap hF_meas.aemeasurable).symm
  let B : Set (X × X) := {q | dist q.1 q.2 < 4 * η}
  have hB_meas : MeasurableSet B :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have hinner_le : ∀ q : X × X, (∫⁻ t, F q t ∂ν) ≤ B.indicator 1 q := by
    intro ⟨x, y⟩
    have hmeas_t : MeasurableSet {t : Fin (N0 + 1) → ℝ | ((x, y), t) ∈ S} :=
      hS_meas.preimage (measurable_const.prodMk measurable_id)
    have hlint : (∫⁻ t, F (x, y) t ∂ν) = ν {t : Fin (N0 + 1) → ℝ | ((x, y), t) ∈ S} := by
      have hfun : (fun t => F (x, y) t) = ({t | ((x, y), t) ∈ S}).indicator 1 := by
        ext t
        by_cases h : ((x, y), t) ∈ S <;> simp [F, h]
      rw [hfun, lintegral_indicator_one hmeas_t]
    rw [hlint]
    by_cases hxy : dist x y < 4 * η
    · simp only [B, mem_ofPred_eq, hxy, indicator_of_mem, Pi.one_apply]
      calc
        ν {t | ((x, y), t) ∈ S} ≤ ν univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    · have h4 : 4 * η ≤ dist x y := not_lt.mp hxy
      obtain ⟨j₀, hj₀⟩ := hφ_sep x y h4
      have ha : δ * (φ j₀ x - φ j₀ y) ≠ 0 := mul_ne_zero hδ_pos.ne' (sub_ne_zero.mpr hj₀)
      have hset :
          {t : Fin (N0 + 1) → ℝ | ((x, y), t) ∈ S} =
            {t : Fin (N0 + 1) → ℝ |
              (h₀ x - h₀ y) + ∑ j : Fin (N0 + 1), (δ * (φ j x - φ j y)) * t j = 0} := by
        ext t
        simp only [S, H, mem_ofPred_eq]
        have hid :
            (h₀ x - h₀ y) + ∑ j, (δ * (φ j x - φ j y)) * t j =
              (h₀ x + ∑ j, (δ * t j) * φ j x) - (h₀ y + ∑ j, (δ * t j) * φ j y) := by
          have hterm : ∀ j, (δ * (φ j x - φ j y)) * t j = (δ * t j) * φ j x - (δ * t j) * φ j y :=
            fun j => by ring
          simp_rw [hterm, Finset.sum_sub_distrib]
          ring
        constructor <;> intro h <;> linarith
      rw [hset, measure_pi_hyperplane_eq_zero _ j₀ ha (h₀ x - h₀ y)]
      exact zero_le
  have hRHS_le : (∫⁻ q, (∫⁻ t, F q t ∂ν) ∂(μ.prod μ)) ≤ M := by
    calc
      (∫⁻ q, (∫⁻ t, F q t ∂ν) ∂(μ.prod μ))
          ≤ ∫⁻ q, B.indicator 1 q ∂(μ.prod μ) := lintegral_mono hinner_le
      _ = ∫⁻ x, (∫⁻ y, B.indicator 1 (x, y) ∂μ) ∂μ :=
            lintegral_prod _ (measurable_const.indicator hB_meas).aemeasurable
      _ = ∫⁻ x, μ (Metric.ball x (4 * η)) ∂μ := by
            refine lintegral_congr fun x => ?_
            have hfun :
                (fun y => B.indicator (1 : X × X → ℝ≥0∞) (x, y)) =
                  (Metric.ball x (4 * η)).indicator 1 := by
              ext y
              by_cases h : dist y x < 4 * η
              · have h' : dist x y < 4 * η := by rwa [dist_comm]
                simp [B, Metric.mem_ball, h, h']
              · have h' : ¬ dist x y < 4 * η := by rwa [dist_comm]
                simp [B, Metric.mem_ball, h, h']
            rw [hfun, lintegral_indicator_one Metric.isOpen_ball.measurableSet]
      _ ≤ ∫⁻ _x, M ∂μ := lintegral_mono hball_le
      _ = M := by simp
  have hLHS_lt : (∫⁻ t, (∫⁻ q, F q t ∂(μ.prod μ)) ∂ν) < c₂ :=
    (hswap.le.trans hRHS_le).trans_lt hM_lt
  let Q : Set (Fin (N0 + 1) → ℝ) := Set.univ.pi (fun _ => Icc (0 : ℝ) 1)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hQ_one : ν Q = 1 := by
    simp only [ν, Q, Measure.pi_pi]
    simp [μ₀, Real.volume_Icc]
  have hQ_ae : ∀ᵐ t ∂ν, t ∈ Q := by
    rw [ae_iff]
    have hcompl : ν Qᶜ = 0 := by
      rw [measure_compl hQ_meas (measure_ne_top ν Q), measure_univ, hQ_one, tsub_self]
    exact hcompl
  have hex_t : ∃ t ∈ Q, (∫⁻ q, F q t ∂(μ.prod μ)) < c₂ := by
    by_contra hall
    push Not at hall
    have hae : ∀ᵐ t ∂ν, c₂ ≤ ∫⁻ q, F q t ∂(μ.prod μ) := hQ_ae.mono fun t ht => hall t ht
    have hge : c₂ ≤ ∫⁻ t, (∫⁻ q, F q t ∂(μ.prod μ)) ∂ν := by
      calc
        c₂ = ∫⁻ _t, c₂ ∂ν := by simp
        _ ≤ ∫⁻ t, (∫⁻ q, F q t ∂(μ.prod μ)) ∂ν := lintegral_mono_ae hae
    exact not_lt_of_ge hge hLHS_lt
  obtain ⟨t, htQ, ht_lt⟩ := hex_t
  let gt_fun : C(X, ℝ) :=
    ⟨fun x => g₀.val x + ∑ j : Fin (N0 + 1), (δ * t j) * φ j x, by
      refine g₀.val.continuous.add (continuous_finsetSum _ fun j _ => ?_)
      exact continuous_const.mul (φ j).continuous⟩
  have hgt_mem : gt_fun ∈ ESet p := by
    refine ⟨?_, ?_⟩
    · simp [gt_fun, g₀.prop.1, hφ_p]
    · intro x
      refine add_nonneg (g₀.prop.2 x) (Finset.sum_nonneg fun j _ => ?_)
      have ht0 : 0 ≤ t j := (htQ j (mem_univ j)).1
      exact mul_nonneg (mul_nonneg hδ_pos.le ht0) (hφ_nonneg j x)
  let gt : ESet p := ⟨gt_fun, hgt_mem⟩
  refine ⟨gt, ?_, ?_⟩
  · have hle : dist gt.val g₀.val ≤ ε / 2 := by
      rw [ContinuousMap.dist_le (by positivity)]
      intro x
      rw [Real.dist_eq]
      have hsub : gt.val x - g₀.val x = ∑ j : Fin (N0 + 1), (δ * t j) * φ j x := by
        simp [gt, gt_fun]
      rw [hsub]
      calc
        |∑ j : Fin (N0 + 1), (δ * t j) * φ j x|
            ≤ ∑ j : Fin (N0 + 1), |(δ * t j) * φ j x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (N0 + 1), δ := Finset.sum_le_sum fun j _ => by
              have ht0 : 0 ≤ t j := (htQ j (mem_univ j)).1
              have ht1 : t j ≤ 1 := (htQ j (mem_univ j)).2
              have hnn : 0 ≤ (δ * t j) * φ j x :=
                mul_nonneg (mul_nonneg hδ_pos.le ht0) (hφ_nonneg j x)
              rw [abs_of_nonneg hnn]
              calc
                (δ * t j) * φ j x ≤ (δ * 1) * 1 := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left ht1 hδ_pos.le)
                    (hφ_le_one j x) (hφ_nonneg j x) (by linarith)
                _ = δ := by ring
        _ = ((N0 + 1 : ℕ) : ℝ) * δ := by simp
        _ = ε / 2 := by
              dsimp [δ]
              have hN : ((N0 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hN]
    exact lt_of_le_of_lt hle (by linarith)
  · intro r
    have hmeas_q : MeasurableSet {q : X × X | (q, t) ∈ S} :=
      hS_meas.preimage (measurable_id.prodMk measurable_const)
    have hlint : (∫⁻ q, F q t ∂(μ.prod μ)) = (μ.prod μ) {q : X × X | (q, t) ∈ S} := by
      have hfun : (fun q => F q t) = ({q | (q, t) ∈ S}).indicator 1 := by
        ext q
        by_cases h : (q, t) ∈ S <;> simp [F, h]
      rw [hfun, lintegral_indicator_one hmeas_q]
    rw [hlint] at ht_lt
    let L : Set X := {x | dist p x + gt.val x = r}
    have hsub : L ×ˢ L ⊆ {q : X × X | (q, t) ∈ S} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [L, mem_ofPred_eq] at hx hy
      simp only [S, H, h₀, mem_ofPred_eq]
      change dist p x + g₀.val x + ∑ j, (δ * t j) * φ j x =
        dist p y + g₀.val y + ∑ j, (δ * t j) * φ j y
      have hx' : dist p x + (g₀.val x + ∑ j, (δ * t j) * φ j x) = r := hx
      have hy' : dist p y + (g₀.val y + ∑ j, (δ * t j) * φ j y) = r := hy
      linarith
    have hsq : μ L ^ 2 < c ^ 2 := by
      calc
        μ L ^ 2 = μ L * μ L := sq _
        _ = (μ.prod μ) (L ×ˢ L) := (Measure.prod_prod L L).symm
        _ ≤ (μ.prod μ) {q : X × X | (q, t) ∈ S} := measure_mono hsub
        _ < c ^ 2 := ht_lt
    by_contra hge
    have hle : c ≤ μ L := not_lt.mp hge
    have hsq_le : c ^ 2 ≤ μ L ^ 2 := by simpa [sq] using mul_le_mul' hle hle
    exact not_lt_of_ge hsq_le hsq

end Problem

theorem solution :
    ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
      [MeasurableSpace X] [BorelSpace X] (T : X → X),
      Continuous T → (∀ x, DenseRange fun n : ℕ => T^[n] x) →
      ∀ μ : Measure X, IsProbabilityMeasure μ → MeasurePreserving T μ μ →
        (∀ ν : Measure X, IsProbabilityMeasure ν → MeasurePreserving T ν ν → ν = μ) →
        ∃ (p : X) (d : MetricSpace X), NullBallFrontiers μ d p := by
  intro X _ _ _ _ _ T _ hmin μ _ hmp _
  by_cases hfin : Finite X
  · refine ⟨Classical.arbitrary X, inferInstance, rfl, fun r _ => ?_⟩
    have hcl : IsClosed (Metric.ball (Classical.arbitrary X) r) :=
      (Set.toFinite _).isClosed
    rw [frontier, hcl.closure_eq, Metric.isOpen_ball.interior_eq, sdiff_self, measure_empty]
  · have : Infinite X := not_finite_iff_infinite.mp hfin
    have : NullSingletonClass μ := Problem.noAtoms_of_infinite_minimal hmin hmp
    let p : X := Classical.arbitrary X
    have : CompleteSpace (Problem.ESet p) :=
      (Problem.isClosed_ESet p).completeSpace_coe
    have : Nonempty (Problem.ESet p) :=
      ⟨⟨0, ⟨rfl, fun _ => le_rfl⟩⟩⟩
    have hdense : Dense (⋂ m : ℕ, Problem.USet μ p m) :=
      dense_iInter_of_isOpen_nat
        (fun m => Problem.isOpen_USet μ p m)
        (fun m => Problem.dense_USet μ p m)
    obtain ⟨g, hg⟩ := hdense.nonempty
    refine ⟨p, Problem.perturbedMetric g.val,
      Problem.perturbedMetric_top g.val, fun r _ => ?_⟩
    have hnull : μ {x | dist p x + g.val x = r} = 0 := by
      by_contra hne
      have hpos : 0 < μ {x | dist p x + g.val x = r} := pos_iff_ne_zero.mpr hne
      have htop : μ {x | dist p x + g.val x = r} ≠ ⊤ := measure_ne_top μ _
      have hrpos : 0 < (μ {x | dist p x + g.val x = r}).toReal := ENNReal.toReal_pos hne htop
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hrpos
      have hlt := mem_iInter.mp hg m r
      have hle : ((m : ℝ≥0∞) + 1)⁻¹ ≤ μ {x | dist p x + g.val x = r} := by
        rw [← ENNReal.ofReal_toReal htop]
        have hinv : ((m : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
          simp [ENNReal.ofReal_add]
        rw [hinv]
        exact ENNReal.ofReal_le_ofReal hm.le
      exact not_lt_of_ge hle hlt
    exact measure_mono_null
      (Problem.frontier_ball_perturbedMetric_subset p g.val g.prop.1 g.prop.2 r)
      hnull
