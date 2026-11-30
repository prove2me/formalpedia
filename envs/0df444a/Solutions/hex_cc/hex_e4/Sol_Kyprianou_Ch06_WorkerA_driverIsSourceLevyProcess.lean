-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.driverIsSourceLevyProcess
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:33:10.887017+00:00
-- url     : https://prove2.me/submissions/bc8470ba-de15-4272-8ded-391d009614c1

import Theorems.hex_f2.hex_fa.Thm_AvramDividend_Classical_avram_a06_compoundPoissonCadlagAE_public
import Theorems.hex_fe.hex_4c.Thm_AvramDividend_Classical_avram_a06_compoundPoissonStartsZeroAE_public
import Theorems.hex_fe.hex_02.Thm_Kyprianou_Ch01_aggregateClaims_hasIndependentIncrements
import Theorems.hex_19.hex_96.Thm_Kyprianou_Ch01_riskSurplus_increment_stationary
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch01
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
/-- Jump counts are measurable in any σ-algebra in which the interarrivals are. -/
theorem cpIncr_aux_jumpCount_measurable {Ω : Type*} (m : MeasurableSpace Ω)
    (τ : ℕ → Ω → ℝ) (hτ : ∀ n, Measurable[m] (τ n)) (u : ℝ) :
    Measurable[m] (fun ω => ProbabilityTheory.jumpCount
      (fun n => ProbabilityTheory.arrival τ n ω) u) := by
  classical
  have hT : ∀ n, Measurable[m] (fun ω => ProbabilityTheory.arrival τ n ω) := fun n =>
    Finset.measurable_sum _ (fun i _ => hτ i)
  refine @measurable_to_countable' ℕ Ω _ _ m _ (fun n => ?_)
  have hiff : ∀ ω, ProbabilityTheory.jumpCount (fun n => ProbabilityTheory.arrival τ n ω) u = n ↔
      ((u < ProbabilityTheory.arrival τ n ω ∧ ∀ k < n, ProbabilityTheory.arrival τ k ω ≤ u) ∨
        (n = 0 ∧ ∀ k, ProbabilityTheory.arrival τ k ω ≤ u)) := by
    intro ω
    set T := fun n => ProbabilityTheory.arrival τ n ω
    show sInf {k | u < T k} = n ↔ _
    by_cases hne : ({k | u < T k} : Set ℕ).Nonempty
    · have hmem := Nat.sInf_mem hne
      constructor
      · intro h
        left
        refine ⟨h ▸ hmem, fun k hk => ?_⟩
        by_contra hc
        have := Nat.sInf_le (show k ∈ {k | u < T k} from lt_of_not_ge hc)
        omega
      · rintro (⟨h1, h2⟩ | ⟨h0, h2⟩)
        · apply le_antisymm (Nat.sInf_le h1)
          by_contra hc
          push Not at hc
          exact absurd (h2 _ hc) (not_le.mpr hmem)
        · obtain ⟨k, hk⟩ := hne
          exact absurd (h2 k) (not_le.mpr hk)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty]
      have hall : ∀ k, T k ≤ u := by
        intro k
        by_contra hc
        have : k ∈ ({k | u < T k} : Set ℕ) := lt_of_not_ge hc
        rw [hne] at this
        exact this
      constructor
      · intro h; right; exact ⟨h.symm, hall⟩
      · rintro (⟨h1, -⟩ | ⟨h0, -⟩)
        · exact absurd (hall n) (not_le.mpr h1)
        · exact h0.symm
  have : (fun ω => ProbabilityTheory.jumpCount
      (fun n => ProbabilityTheory.arrival τ n ω) u) ⁻¹' {n} =
      ({ω | u < ProbabilityTheory.arrival τ n ω} ∩
        ⋂ k ∈ Finset.range n, {ω | ProbabilityTheory.arrival τ k ω ≤ u}) ∪
      ({ω | n = 0} ∩ ⋂ k, {ω | ProbabilityTheory.arrival τ k ω ≤ u}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_range]
    rfl
  rw [this]
  exact MeasurableSet.union (MeasurableSet.inter (measurableSet_lt measurable_const
    (hT n)) (Finset.measurableSet_biInter _ fun k _ =>
      measurableSet_le (hT k) measurable_const))
    (MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.iInter fun k =>
      measurableSet_le (hT k) measurable_const))

/-- Aggregate claims at a fixed time are a finite sum over the jump count. -/
theorem cpIncr_aux_aggregateClaims_eq {Ω : Type*} (arrival claims : ℕ → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    aggregateClaims arrival claims u ω =
      ∑ j ∈ Finset.range (ProbabilityTheory.jumpCount
        (fun k => ProbabilityTheory.arrival arrival k ω) (u : ℝ)), claims j ω := by
  simp [aggregateClaims, ProbabilityTheory.compoundPoisson, ProbabilityTheory.piecewisePath]

/-- Aggregate claims at a fixed time are measurable. -/
theorem cpIncr_aux_aggregateClaims_measurable {Ω : Type*} [MeasurableSpace Ω]
    (arrival claims : ℕ → Ω → ℝ) (hA : ∀ n, Measurable (arrival n))
    (hY : ∀ n, Measurable (claims n)) (u : ℝ≥0) :
    Measurable (aggregateClaims arrival claims u) := by
  have hN := cpIncr_aux_jumpCount_measurable _ arrival hA (u : ℝ)
  have hG : Measurable (fun p : Ω × ℕ => ∑ i ∈ Finset.range p.2, claims i p.1) :=
    measurable_from_prod_countable_left (fun n => by
      simpa using Finset.measurable_sum (Finset.range n) (fun i _ => hY i))
  have heq : aggregateClaims arrival claims u =
      (fun p : Ω × ℕ => ∑ i ∈ Finset.range p.2, claims i p.1) ∘
        (fun ω => (ω, ProbabilityTheory.jumpCount
          (fun k => ProbabilityTheory.arrival arrival k ω) (u : ℝ))) := by
    funext ω; exact cpIncr_aux_aggregateClaims_eq arrival claims u ω
  rw [heq]
  exact hG.comp (measurable_id.prodMk hN)

theorem solution
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Lambda → Real) (hr : 0 < r)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q) :
    Kyprianou.Ch06.IsRealLevyProcess Q
      (fun t => LevyFoundations.compoundPoisson 0 tau Y (t : Real)) := by
  let Z : NNReal → Lambda → Real := fun t => LevyFoundations.compoundPoisson 0 tau Y (t : Real)
  have hD : ProbabilityTheory.IsCompoundPoissonDriver tau Y r F Q :=
    ⟨hd.measurable_interarrival, hd.measurable_mark, hd.indep, hd.law_interarrival, hd.law_mark⟩
  have hmeas (t : NNReal) : Measurable (Z t) :=
    cpIncr_aux_aggregateClaims_measurable tau Y hd.measurable_interarrival hd.measurable_mark t
  refine ⟨hmeas, ?_, ?_, ?_, ?_⟩
  · exact AvramDividend.Classical.avram_a06_compoundPoissonStartsZeroAE_public hd hr 0
  · intro s t
    have h := riskSurplus_increment_stationary Q tau Y r hr F hD 0 s (s+t)
      (le_add_of_nonneg_right (show 0 ≤ t from bot_le))
    have hneg := congrArg (Measure.map (fun x : Real => -x)) h
    have h1 : Measurable (fun w => riskSurplus tau Y 0 0 (s+t) w -
        riskSurplus tau Y 0 0 s w) := by
      simp only [riskSurplus, zero_mul, zero_add, zero_sub]
      exact (hmeas (s+t)).neg.sub (hmeas s).neg
    have h2 : Measurable (riskSurplus tau Y 0 0 (s+t-s)) := by
      change Measurable (fun w => riskSurplus tau Y 0 0 (s+t-s) w)
      simp only [riskSurplus, zero_mul, zero_add, zero_sub]
      exact (hmeas _).neg
    rw [Measure.map_map measurable_neg h1, Measure.map_map measurable_neg h2] at hneg
    have hL : (fun x : Real => -x) ∘ (fun w => riskSurplus tau Y 0 0 (s+t) w -
        riskSurplus tau Y 0 0 s w) = fun w => Z (s+t) w - Z s w := by
      funext w
      change - (riskSurplus tau Y 0 0 (s+t) w - riskSurplus tau Y 0 0 s w) =
        aggregateClaims tau Y (s+t) w - aggregateClaims tau Y s w
      simp [riskSurplus]
      ring
    have hR : (fun x : Real => -x) ∘ riskSurplus tau Y 0 0 (s+t-s) = Z t := by
      funext w
      change -(riskSurplus tau Y 0 0 (s+t-s) w) = aggregateClaims tau Y t w
      simp [riskSurplus]
    rw [hL,hR] at hneg
    exact hneg
  · intro n times ht A hA
    have hi := aggregateClaims_hasIndependentIncrements Q tau Y r hr F hD n times ht.monotone
    have h := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi Finset.univ (fun i _ => hA i)
    have heq : (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        ProbabilityTheory.increment (fun t => aggregateClaims tau Y t)
          (times i.castSucc) (times i.succ) ⁻¹' A i) =
        {w | ∀ i : Fin n, Z (times i.succ) w - Z (times i.castSucc) w ∈ A i} := by
      ext w
      simp [ProbabilityTheory.increment] <;> rfl
    rw [heq] at h
    exact h
  · filter_upwards [AvramDividend.Classical.avram_a06_compoundPoissonCadlagAE_public hd hr 0]
      with w hw t
    obtain ⟨hc,l,hl⟩ := hw (t : Real)
    have hright : ContinuousWithinAt (fun u : NNReal => (u : Real)) (Ici t) t :=
      NNReal.continuous_coe.continuousWithinAt
    refine ⟨hc.comp hright (fun u hu => NNReal.coe_le_coe.mpr hu), ?_⟩
    right
    refine ⟨l, hl.comp ?_⟩
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => NNReal.coe_lt_coe.mpr hu)
