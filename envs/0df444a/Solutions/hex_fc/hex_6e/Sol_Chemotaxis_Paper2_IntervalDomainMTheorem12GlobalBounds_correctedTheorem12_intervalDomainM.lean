-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds.correctedTheorem12_intervalDomainM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:18:49.7545+00:00
-- url     : https://prove2.me/submissions/54a490e6-b206-4404-b2f3-5e31da1a22db

import Definitions.hex_7a.hex_6d.Def_Chemotaxis_PDE_Interval_CoupledClassicalRegularity
import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_b6.hex_73.Def_Chemotaxis_PDE_Interval_IntervalResolverLaplacianTransfer
import Definitions.hex_e8.hex_46.Def_Chemotaxis_PDE_Interval_IntervalSemigroupNeumann
import Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
import Definitions.hex_4b.hex_6b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildClosedSpatial
import Definitions.hex_73.hex_97.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildLogisticTimeDerivative
import Definitions.hex_51.hex_5b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildTimeDerivativeClosed
import Definitions.hex_c9.hex_82.Def_Chemotaxis_Paper2_IntervalDomainMLpTimeLeibniz
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_28.hex_9c.Def_Chemotaxis_Paper2_IntervalDomainMMaximalContinuationAlternative
import Definitions.hex_1f.hex_4c.Def_Chemotaxis_Paper2_IntervalDomainPositiveWindowK1OnEndpoint
import Definitions.hex_e7.hex_14.Def_Chemotaxis_Paper2_IntervalMildRegularityFromSpectrum
import Definitions.hex_23.hex_58.Def_Chemotaxis_Paper2_IntervalResolverTimeFromJointUT
import Mathlib
import Theorems.hex_d5.hex_60.Thm_Chemotaxis_IntervalDomainExistence_MoserAgmonInequality_agmonAbsorbedInterpolationBefore_of_classical_of_lp_bootstrap
import Theorems.hex_5f.hex_63.Thm_Chemotaxis_IntervalDomainExistence_intervalDomainClassicalRegularity_congr_Ioo
import Theorems.hex_6d.hex_73.Thm_Chemotaxis_MaxPrincipleAtoms_interior_max_point_of_solution
import Theorems.hex_05.hex_f3.Thm_Chemotaxis_Paper2_IntervalDomainLpBootstrapEnergyInequality_intervalDomain_LpBootstrapEnergyInequality_of_regularity
import Theorems.hex_48.hex_81.Thm_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit_positiveFloorPicardDataM_exists_uniform
import Theorems.hex_4d.hex_31.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_intervalDomainClassicalRegularity_of_strict_subhorizons
import Theorems.hex_20.hex_00.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_reachablePastM_of_bounded
import Theorems.hex_fe.hex_ce.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_timeShiftInitialTraceM
import Theorems.hex_2d.hex_d0.Thm_Chemotaxis_Paper2_IntervalDomainMPiecewiseClassical_splice_isClassical
import Theorems.hex_bf.hex_e6.Thm_Chemotaxis_Paper2_IntervalDomainMRestartedLpLinfGeneral_solutionSlice_le_of_restart_affine_lp_general
import Theorems.hex_6a.hex_8c.Thm_Chemotaxis_Paper2_IntervalDomainM_critical_bootstrap_linear_damping_global
import Theorems.hex_16.hex_86.Thm_Chemotaxis_Paper2_IntervalDomainM_critical_lp_power_bounded_before
import Theorems.hex_5d.hex_b0.Thm_Chemotaxis_Paper2_IntervalDomainM_critical_lp_power_bounded_global
import Theorems.hex_6d.hex_ba.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classicalSolution_overlap_unique
import Theorems.hex_2a.hex_a6.Thm_Chemotaxis_Paper2_IntervalDomainM_lp_power_bounded_before_of_linear_damping
import Theorems.hex_40.hex_25.Thm_Chemotaxis_Paper2_IntervalDomainM_slow_bounded_before
import Theorems.hex_2d.hex_70.Thm_Chemotaxis_Paper2_IntervalDomainM_slow_lp_energy_damping_global
import Theorems.hex_07.hex_4f.Thm_Chemotaxis_Paper2_IntervalDomainM_slow_lp_power_bounded_before
import Theorems.hex_18.hex_22.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinfConstruction_solutionSlice_le_of_restart_affine_lp
import Theorems.hex_09.hex_45.Thm_Chemotaxis_Paper2_Lemma31Closure_Lemma_3_1_intervalDomain
import Theorems.hex_46.hex_6b.Thm_Chemotaxis_Paper2_Lemma31Closure_boundary_max_point_left
import Theorems.hex_7d.hex_4b.Thm_Chemotaxis_Paper2_Lemma31Closure_boundary_max_point_right
import Theorems.hex_df.hex_ae.Thm_Chemotaxis_Paper2_Lemma31Closure_supNorm_nonincr_core
import Theorems.hex_66.hex_55.Thm_Chemotaxis_Paper2_TimeShift_regularityTimeShiftWorks
import Theorems.hex_d9.hex_2d.Thm_Chemotaxis_Paper2_conjugateMildMChemDivJointRep_jointContinuousOn
import Theorems.hex_bb.hex_91.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_hasDerivAt_time
import Theorems.hex_5d.hex_fc.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_hasDerivAt_time_Icc
import Theorems.hex_7a.hex_b1.Thm_Chemotaxis_Paper2_conjugateMildM_chemHessian_decomposition_after
import Theorems.hex_78.hex_77.Thm_Chemotaxis_Paper2_conjugateMildM_logisticDuhamel_hasDerivAt_time
import Theorems.hex_4a.hex_79.Thm_Chemotaxis_Paper2_conjugateMildM_timeSlice_continuousOn_Ioc
import Theorems.hex_8d.hex_66.Thm_Chemotaxis_Paper2_intervalConjugateDuhamelMapM_initialApproach
import Theorems.hex_ee.hex_a1.Thm_Chemotaxis_Paper2_intervalDomain_crossDiffusionBootstrapEstimate_sharp_explicit
import Theorems.hex_4f.hex_60.Thm_Chemotaxis_Paper2_intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder

set_option maxSynthPendingDepth 3

section
open Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise continuity in the first variable and a uniform positive-power
Holder modulus in the second variable imply joint continuity on a product set. -/
theorem jointContinuousOn_of_timeSlices_and_uniformHolder
    {f : ℝ → ℝ → ℝ} {I X : Set ℝ} {K theta : ℝ}
    (hK : 0 ≤ K) (htheta : 0 < theta)
    (htime : ∀ x ∈ X, ContinuousOn (fun t ↦ f t x) I)
    (hholder : ∀ t ∈ I, ∀ x ∈ X, ∀ y ∈ X,
      |f t x - f t y| ≤ K * |x - y| ^ theta) :
    ContinuousOn (Function.uncurry f) (I ×ˢ X) := by
  rw [Metric.continuousOn_iff]
  intro q hq eps heps
  obtain ⟨hqI, hqX⟩ := Set.mem_prod.mp hq
  have heps2 : 0 < eps / 2 := by linarith
  have htime_q := htime q.2 hqX
  rw [Metric.continuousOn_iff] at htime_q
  obtain ⟨delta_t, hdelta_t, htime_delta⟩ :=
    htime_q q.1 hqI (eps / 2) heps2
  let modulus : ℝ × ℝ → ℝ :=
    fun z ↦ K * |z.2 - q.2| ^ theta
  have hmodulus_cont : Continuous modulus := by
    dsimp [modulus]
    have habs_cont : Continuous (fun z : ℝ × ℝ ↦ |z.2 - q.2|) := by
      fun_prop
    exact continuous_const.mul
      (habs_cont.rpow_const (fun _ ↦ Or.inr htheta.le))
  have hmodulus_q : modulus q = 0 := by
    simp [modulus, htheta.ne']
  have hmodulus_cont_at : ContinuousAt modulus q :=
    hmodulus_cont.continuousAt
  rw [Metric.continuousAt_iff] at hmodulus_cont_at
  obtain ⟨delta_x, hdelta_x, hmodulus_delta⟩ :=
    hmodulus_cont_at (eps / 2) heps2
  refine ⟨min delta_t delta_x, lt_min hdelta_t hdelta_x, ?_⟩
  intro z hz hzdist
  obtain ⟨hzI, hzX⟩ := Set.mem_prod.mp hz
  have hzdist_t : dist z.1 q.1 < delta_t := by
    calc
      dist z.1 q.1 ≤ dist z q := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      _ < delta_t := lt_of_lt_of_le hzdist (min_le_left _ _)
  have hzdist_x : dist z q < delta_x :=
    lt_of_lt_of_le hzdist (min_le_right _ _)
  have htime_close := htime_delta z.1 hzI hzdist_t
  have hmodulus_close := hmodulus_delta hzdist_x
  have hmodulus_nonneg : 0 ≤ modulus z :=
    mul_nonneg hK (Real.rpow_nonneg (abs_nonneg _) _)
  have hspace_close : K * |z.2 - q.2| ^ theta < eps / 2 := by
    rw [hmodulus_q, Real.dist_eq, sub_zero,
      abs_of_nonneg hmodulus_nonneg] at hmodulus_close
    exact hmodulus_close
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
  calc
    |f z.1 z.2 - f q.1 q.2|
        ≤ |f z.1 z.2 - f z.1 q.2| +
            |f z.1 q.2 - f q.1 q.2| :=
          abs_sub_le _ _ _
    _ < eps / 2 + eps / 2 := by
      apply add_lt_add_of_le_of_lt
      · exact (hholder z.1 hzI z.2 hzX q.2 hqX).trans
          hspace_close.le
      · simpa [Real.dist_eq] using htime_close
    _ = eps := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A Holder modulus uniform on every positive-time strip is enough for joint
continuity on the open positive-time slab.  The modulus may deteriorate as the
lower time cutoff tends to zero. -/
theorem jointContinuousOn_Ioo_of_timeSlices_and_positiveStripHolder
    {f : ℝ → ℝ → ℝ} {T : ℝ} {X : Set ℝ} {theta : ℝ}
    (htheta : 0 < theta)
    (htime : ∀ x ∈ X,
      ContinuousOn (fun t ↦ f t x) (Set.Ioo (0 : ℝ) T))
    (hholder : ∀ tau : ℝ, 0 < tau →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc tau T, ∀ x ∈ X, ∀ y ∈ X,
        |f t x - f t y| ≤ K * |x - y| ^ theta) :
    ContinuousOn (Function.uncurry f)
      (Set.Ioo (0 : ℝ) T ×ˢ X) := by
  intro q hq
  obtain ⟨hq_time, hqX⟩ := Set.mem_prod.mp hq
  let tau : ℝ := q.1 / 2
  have htau_pos : 0 < tau := by
    dsimp [tau]
    linarith [hq_time.1]
  have htau_q : tau < q.1 := by
    dsimp [tau]
    linarith [hq_time.1]
  obtain ⟨K, hK, hKholder⟩ := hholder tau htau_pos
  have htime_local : ∀ x ∈ X,
      ContinuousOn (fun t ↦ f t x) (Set.Ioo tau T) := by
    intro x hx
    exact (htime x hx).mono (by
      intro t ht
      exact ⟨htau_pos.trans ht.1, ht.2⟩)
  have hholder_local : ∀ t ∈ Set.Ioo tau T, ∀ x ∈ X, ∀ y ∈ X,
      |f t x - f t y| ≤ K * |x - y| ^ theta := by
    intro t ht x hx y hy
    exact hKholder t ⟨ht.1.le, ht.2.le⟩ x hx y hy
  have hjoint_local :=
    jointContinuousOn_of_timeSlices_and_uniformHolder
      hK htheta htime_local hholder_local
  have hq_local : q ∈ Set.Ioo tau T ×ˢ X :=
    Set.mem_prod.mpr ⟨⟨htau_q, hq_time.2⟩, hqX⟩
  apply (hjoint_local q hq_local).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Set.Ioi tau ×ˢ Set.univ,
    prod_mem_nhds (Ioi_mem_nhds htau_q) Filter.univ_mem, ?_⟩
  intro z hz
  obtain ⟨hz_open, hz_global⟩ := hz
  obtain ⟨hz_tau, _hz_univ⟩ := Set.mem_prod.mp hz_open
  obtain ⟨hz_time, hzX⟩ := Set.mem_prod.mp hz_global
  exact Set.mem_prod.mpr ⟨⟨hz_tau, hz_time.2⟩, hzX⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PaperPositiveInitialDatum.admissible
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    D.initialAdmissible u₀ :=
  h.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The paper-faithful datum projects onto the weaker interior-positivity datum:
the uniform floor `η ≤ u₀ x` with `0 < η` gives `0 < u₀ x` everywhere, in
particular on `D.inside`. -/
lemma PaperPositiveInitialDatum.toPositive
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    PositiveInitialDatum D u₀ := by
  refine ⟨h.1, ?_⟩
  obtain ⟨η, hη, hfloor⟩ := h.2
  intro x _hx
  exact lt_of_lt_of_le hη (hfloor x)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma IsPaper2Bounded.of_forall_ge_supNorm_le
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u : ℝ → D.Point → ℝ} {T M : ℝ}
    (h : ∀ t, T ≤ t → D.supNorm (u t) ≤ M) :
    IsPaper2Bounded D u := by
  exact ⟨M, eventually_atTop.mpr ⟨T, h⟩⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Helper: under continuous `M` on `(0, T)` and the pointwise-nonpositive-derivative
hypothesis above a threshold, the threshold persists backwards through `(0, t₀]`
whenever it is exceeded at `t₀`.  Proved by a `sSup` closed-set argument plus
Mathlib's `antitoneOn_of_deriv_nonpos`. -/
lemma threshold_persists_below_of_hasDerivAt_nonpos
    {M : ℝ → ℝ} {t₀ threshold T : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_T : t₀ < T)
    (hM_cont : ContinuousOn M (Set.Ioo 0 T))
    (hM_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, threshold < M t →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt M d t)
    (hM_t₀ : threshold < M t₀) :
    ∀ t ∈ Set.Ioc (0 : ℝ) t₀, threshold < M t := by
  have _ := ht₀_pos
  intro t ht
  obtain ⟨ht_pos, ht_le⟩ := ht
  by_contra h_le
  push Not at h_le
  -- h_le : M t ≤ threshold; M t₀ > threshold ⇒ t ≠ t₀
  have ht_lt_t₀ : t < t₀ := by
    rcases lt_or_eq_of_le ht_le with h | h
    · exact h
    · exfalso
      rw [h] at h_le
      linarith
  -- Closed bounded nonempty set S of times in [t, t₀] where M ≤ threshold
  set S : Set ℝ := Set.Icc t t₀ ∩ M ⁻¹' Set.Iic threshold with hS_def
  have ht_in_S : t ∈ S := ⟨⟨le_refl t, ht_le⟩, h_le⟩
  have hS_bdd : BddAbove S := ⟨t₀, fun s hs => hs.1.2⟩
  have hS_ne : S.Nonempty := ⟨t, ht_in_S⟩
  -- M continuous on Icc t t₀ via restriction
  have hIcc_sub_Ioo : Set.Icc t t₀ ⊆ Set.Ioo (0 : ℝ) T := fun s ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le ht_pos h1, lt_of_le_of_lt h2 ht₀_T⟩
  have hM_cont_Icc : ContinuousOn M (Set.Icc t t₀) := hM_cont.mono hIcc_sub_Ioo
  -- S is closed
  have hS_closed : IsClosed S :=
    hM_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  -- Sup of S is in S (closed bounded nonempty in ℝ)
  set s_star := sSup S with hs_star_def
  have hs_star_mem : s_star ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  obtain ⟨⟨hs_star_t_le, hs_star_le_t₀⟩, hs_star_M_raw⟩ := hs_star_mem
  have hs_star_M : M s_star ≤ threshold := hs_star_M_raw
  -- s_star < t₀ since M s_star ≤ threshold < M t₀
  have hs_star_lt_t₀ : s_star < t₀ := by
    rcases lt_or_eq_of_le hs_star_le_t₀ with h | h
    · exact h
    · exfalso
      rw [h] at hs_star_M
      linarith
  -- For s ∈ Ioc s_star t₀, M s > threshold (else s ∈ S, contradicting sup)
  have hM_gt_on_Ioc :
      ∀ s ∈ Set.Ioc s_star t₀, threshold < M s := by
    intro s ⟨hs_gt, hs_le⟩
    by_contra hM_le
    push Not at hM_le
    have hs_in_S : s ∈ S := ⟨⟨le_trans hs_star_t_le hs_gt.le, hs_le⟩, hM_le⟩
    have := le_csSup hS_bdd hs_in_S
    linarith
  -- Apply antitoneOn_of_deriv_nonpos on Icc s_star t₀
  have hConvex : Convex ℝ (Set.Icc s_star t₀) := convex_Icc _ _
  have hIcc_sub_Ioo' : Set.Icc s_star t₀ ⊆ Set.Ioo (0 : ℝ) T := fun s ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le ht_pos (le_trans hs_star_t_le h1),
      lt_of_le_of_lt h2 ht₀_T⟩
  have hM_cont_Icc' : ContinuousOn M (Set.Icc s_star t₀) :=
    hM_cont.mono hIcc_sub_Ioo'
  -- For each t' ∈ interior Icc s_star t₀ = Ioo s_star t₀: M > threshold, hence
  -- DifferentiableAt M t' with deriv ≤ 0.
  have hM_deriv_Ioo :
      ∀ t' ∈ Set.Ioo s_star t₀,
        DifferentiableAt ℝ M t' ∧ deriv M t' ≤ 0 := by
    intro t' ht'
    have ht'_in_Ioc : t' ∈ Set.Ioc s_star t₀ := ⟨ht'.1, ht'.2.le⟩
    have ht'_gt : threshold < M t' := hM_gt_on_Ioc t' ht'_in_Ioc
    have ht'_in_Ioo : t' ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_of_lt_of_le ht_pos (le_trans hs_star_t_le ht'.1.le),
        lt_of_lt_of_le ht'.2 ht₀_T.le⟩
    obtain ⟨d, hd_nonpos, hd⟩ := hM_deriv t' ht'_in_Ioo ht'_gt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact hd_nonpos
  have hDiff_Ioo : DifferentiableOn ℝ M (Set.Ioo s_star t₀) := fun t' ht' =>
    (hM_deriv_Ioo t' ht').1.differentiableWithinAt
  have hDeriv_nonpos : ∀ t' ∈ interior (Set.Icc s_star t₀), deriv M t' ≤ 0 := by
    intro t' ht'
    rw [interior_Icc] at ht'
    exact (hM_deriv_Ioo t' ht').2
  have hAntitone : AntitoneOn M (Set.Icc s_star t₀) := by
    apply antitoneOn_of_deriv_nonpos hConvex hM_cont_Icc'
    · rw [interior_Icc]
      exact hDiff_Ioo
    · exact hDeriv_nonpos
  -- Apply antitone at s_star and t₀
  have : M t₀ ≤ M s_star := hAntitone
    (Set.left_mem_Icc.mpr hs_star_le_t₀)
    (Set.right_mem_Icc.mpr hs_star_le_t₀)
    hs_star_le_t₀
  linarith
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Chemotaxis.MaxPrincipleAtoms
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.Lemma31Closure
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At ANY spatial argmax (interior OR boundary) of a classical solution
with χ₀ ≤ 0, the time derivative satisfies u_t ≤ u·(a − b·u^α). -/
theorem max_point_slope_bound
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmax : ∀ y, u t y ≤ u t x) :
    intervalDomain.timeDeriv u t x
      ≤ intervalDomainLift (u t) x.1
        * (p.a - p.b * (intervalDomainLift (u t) x.1) ^ p.α) := by
  rcases lt_or_eq_of_le x.2.1 with h0 | h0
  · rcases lt_or_eq_of_le x.2.2 with h1 | h1
    · exact interior_max_point_of_solution hχ hsol ht0 htT ⟨h0, h1⟩ hmax
    · -- Boundary x = 1: reduce to `boundary_max_point_right`.
      have hx11 : x.1 = 1 := h1
      have hmaxlift : ∀ y, intervalDomainLift (u t) y ≤ intervalDomainLift (u t) 1 := by
        intro y
        have hlift1 : intervalDomainLift (u t) 1 = u t x := by
          rw [intervalDomainLift,
            dif_pos (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one, le_refl _⟩)]
          exact congrArg (u t) (Subtype.ext hx11.symm)
        rw [hlift1]
        unfold intervalDomainLift
        split_ifs with hy
        · exact hmax ⟨y, hy⟩
        · exact (hsol.u_pos_prime ht0 htT (x := x)).le
      have hbmr := boundary_max_point_right hχ hsol ht0 htT hmaxlift
      have htd : intervalDomain.timeDeriv u t x
          = deriv (fun r => intervalDomainLift (u r) 1) t := by
        change deriv (fun s => u s x) t = deriv (fun r => intervalDomainLift (u r) 1) t
        congr 1; funext r
        rw [intervalDomainLift,
          dif_pos (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one, le_refl _⟩)]
        exact (congrArg (u r) (Subtype.ext hx11.symm)).symm
      rw [hx11, htd]
      exact hbmr
  · -- Boundary x = 0: reduce to `boundary_max_point_left`.
    have hx10 : x.1 = 0 := h0.symm
    have hmaxlift : ∀ y, intervalDomainLift (u t) y ≤ intervalDomainLift (u t) 0 := by
      intro y
      have hlift0 : intervalDomainLift (u t) 0 = u t x := by
        rw [intervalDomainLift,
          dif_pos (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_refl _, zero_le_one⟩)]
        exact congrArg (u t) (Subtype.ext hx10.symm)
      rw [hlift0]
      unfold intervalDomainLift
      split_ifs with hy
      · exact hmax ⟨y, hy⟩
      · exact (hsol.u_pos_prime ht0 htT (x := x)).le
    have hbml := boundary_max_point_left hχ hsol ht0 htT hmaxlift
    have htd : intervalDomain.timeDeriv u t x
        = deriv (fun r => intervalDomainLift (u r) 0) t := by
      change deriv (fun s => u s x) t = deriv (fun r => intervalDomainLift (u r) 0) t
      congr 1; funext r
      rw [intervalDomainLift,
        dif_pos (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_refl _, zero_le_one⟩)]
      exact (congrArg (u r) (Subtype.ext hx10.symm)).symm
    rw [hx10, htd]
    exact hbml
end Chemotaxis.Paper2.Lemma31Closure
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.IntervalDomainExistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- `intervalDomainClassicalRegularity` restricts from a longer horizon to a
shorter horizon. -/
lemma intervalDomainClassicalRegularity_mono
    {Tshort Tlong : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hTL : Tshort ≤ Tlong)
    (hreg : intervalDomainClassicalRegularity Tlong u v) :
    intervalDomainClassicalRegularity Tshort u v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hreg.1 t ⟨ht.1, lt_of_lt_of_le ht.2 hTL⟩
  · intro x t ht
    obtain ⟨hdiff, hcontU, hcontV⟩ :=
      hreg.2.1 x t ⟨ht.1, lt_of_lt_of_le ht.2 hTL⟩
    exact ⟨hdiff,
      hcontU.mono (Set.Ioo_subset_Ioo_right hTL),
      hcontV.mono (Set.Ioo_subset_Ioo_right hTL)⟩
  · obtain ⟨hjU, hjV⟩ := hreg.2.2.1
    exact ⟨hjU.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _)),
      hjV.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _))⟩
  · intro t ht
    exact hreg.2.2.2.1 t ⟨ht.1, lt_of_lt_of_le ht.2 hTL⟩
  · intro t ht
    exact hreg.2.2.2.2.1 t ⟨ht.1, lt_of_lt_of_le ht.2 hTL⟩
  · obtain ⟨hjU, hjV⟩ := hreg.2.2.2.2.2.1
    exact ⟨hjU.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _)),
      hjV.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _))⟩
  · obtain ⟨hjU, hjV⟩ := hreg.2.2.2.2.2.2
    exact ⟨hjU.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _)),
      hjV.mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hTL) (le_refl _))⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Helper: `intervalDomainSupNorm` is nonneg.  When BddAbove holds, it's the
sup of nonneg values ≥ 0.  When NOT BddAbove, it equals 0 by definition. -/
lemma intervalDomainSupNorm_nonneg (f : intervalDomainPoint → ℝ) :
    0 ≤ intervalDomainSupNorm f := by
  unfold intervalDomainSupNorm
  by_cases hbdd : BddAbove (Set.range (fun x : intervalDomainPoint => |f x|))
  · exact le_csSup_of_le hbdd ⟨⟨0, le_refl 0, zero_le_one⟩, rfl⟩ (abs_nonneg _)
  · show 0 ≤ sSup (Set.range fun x => |f x|)
    rw [Real.sSup_def, dif_neg (by simp [hbdd])]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- When NOT BddAbove, `intervalDomainSupNorm` equals 0. -/
 lemma intervalDomainSupNorm_eq_zero_of_not_bddAbove
    {f : intervalDomainPoint → ℝ}
    (h : ¬BddAbove (Set.range (fun x => |f x|))) :
    intervalDomainSupNorm f = 0 := by
  unfold intervalDomainSupNorm
  rw [Real.sSup_def]
  simp only [h, and_false, ↓reduceDIte]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Initial sup-norm approach for intervalDomain.**

For any classical solution with initial trace, `supNorm(u t)` is close to
`supNorm u₀` for small positive time.

**Proof**: From `InitialTrace`, for ε > 0, ∃ δ > 0 with
`supNorm(u t - u₀) < ε` for `t ∈ (0, δ)`.  When BddAbove holds for the
relevant ranges (the mathematically meaningful case), the triangle inequality
`|u t x| ≤ |u₀ x| + |u t x - u₀ x| ≤ supNorm u₀ + ε` gives the result via
`csSup_le`.  When BddAbove fails, `supNorm(u t) = 0 ≤ supNorm u₀ + ε`. -/
theorem initialSupNormApproach_intervalDomain (p : CM2Params)
    (u₀ : intervalDomain.Point → ℝ) (_hu₀ : PositiveInitialDatum intervalDomain u₀)
    (hbdd_u0 : BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)))
    {T : ℝ} (hT : 0 < T)
    {u v : ℝ → intervalDomain.Point → ℝ}
    (_hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (htrace : InitialTrace intervalDomain u₀ u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ T ∧ ∀ t, 0 < t → t < δ →
      intervalDomain.supNorm (u t) ≤ intervalDomain.supNorm u₀ + ε := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ := htrace ε hε
  refine ⟨min δ₁ T, lt_min hδ₁_pos hT, min_le_right _ _, fun t ht0 htδ => ?_⟩
  have ht_lt_δ₁ : t < δ₁ := lt_of_lt_of_le htδ (min_le_left _ _)
  have hsup_diff : intervalDomainSupNorm (fun x => u t x - u₀ x) < ε :=
    hδ₁_bound t ht0 ht_lt_δ₁
  change intervalDomainSupNorm (u t) ≤ intervalDomainSupNorm u₀ + ε
  by_cases hbdd_ut : BddAbove (Set.range (fun x : intervalDomainPoint => |u t x|))
  · -- BddAbove case: triangle inequality
    have hbdd_diff : BddAbove
        (Set.range (fun x : intervalDomainPoint => |u t x - u₀ x|)) := by
      obtain ⟨M1, hM1⟩ := hbdd_ut; obtain ⟨M2, hM2⟩ := hbdd_u0
      exact ⟨M1 + M2, fun _ ⟨x, hx⟩ => hx ▸
        (abs_sub (u t x) (u₀ x)).trans (add_le_add (hM1 ⟨x, rfl⟩) (hM2 ⟨x, rfl⟩))⟩
    unfold intervalDomainSupNorm
    have : Nonempty intervalDomainPoint :=
      ⟨⟨0, le_refl _, zero_le_one⟩⟩
    have hne : (Set.range (fun x : intervalDomainPoint => |u t x|)).Nonempty :=
      Set.range_nonempty _
    apply csSup_le hne
    rintro _ ⟨x, rfl⟩
    have hxdiff : |u t x - u₀ x| < ε :=
      lt_of_le_of_lt (le_csSup hbdd_diff ⟨x, rfl⟩) hsup_diff
    calc |u t x| = |u₀ x + (u t x - u₀ x)| := by ring_nf
      _ ≤ |u₀ x| + |u t x - u₀ x| := abs_add_le _ _
      _ ≤ sSup (Set.range (fun x => |u₀ x|)) + |u t x - u₀ x| :=
          add_le_add (le_csSup hbdd_u0 ⟨x, rfl⟩) le_rfl
      _ ≤ sSup (Set.range (fun x => |u₀ x|)) + ε := by linarith
  · -- ¬BddAbove: supNorm(u t) = 0
    rw [intervalDomainSupNorm_eq_zero_of_not_bddAbove hbdd_ut]
    linarith [intervalDomainSupNorm_nonneg u₀]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma intervalDomainLift_eventuallyEq_of_pointwise_eq
    {f g : intervalDomainPoint → ℝ}
    (hfg : ∀ x : intervalDomainPoint, f x = g x)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.inside) :
    intervalDomainLift f =ᶠ[nhds x.1] intervalDomainLift g := by
  have hEqOn : Set.EqOn (intervalDomainLift f) (intervalDomainLift g)
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    unfold intervalDomainLift
    simp [hyIcc, hfg ⟨y, hyIcc⟩]
  exact Set.EqOn.eventuallyEq_of_mem hEqOn (isOpen_Ioo.mem_nhds hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma intervalDomainLift_deriv_eventuallyEq_of_pointwise_eq
    {f g : intervalDomainPoint → ℝ}
    (hfg : ∀ x : intervalDomainPoint, f x = g x)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.inside) :
    (fun y => deriv (intervalDomainLift f) y) =ᶠ[nhds x.1]
      (fun y => deriv (intervalDomainLift g) y) := by
  have hEqOn : Set.EqOn
      (fun y => deriv (intervalDomainLift f) y)
      (fun y => deriv (intervalDomainLift g) y)
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hy_inside : (⟨y, hyIcc⟩ : intervalDomainPoint) ∈ intervalDomain.inside := hy
    exact Filter.EventuallyEq.deriv_eq
      (intervalDomainLift_eventuallyEq_of_pointwise_eq hfg hy_inside)
  exact Set.EqOn.eventuallyEq_of_mem hEqOn (isOpen_Ioo.mem_nhds hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma intervalDomainTimeDeriv_eq_of_Ioo_eq
    {T t : ℝ} {u U : ℝ → intervalDomainPoint → ℝ}
    (hEq : ∀ s, 0 < s → s < T → u s = U s)
    (ht0 : 0 < t) (htT : t < T) (x : intervalDomainPoint) :
    intervalDomain.timeDeriv u t x = intervalDomain.timeDeriv U t x := by
  have hEqOn : Set.EqOn (fun s => u s x) (fun s => U s x) (Set.Ioo (0 : ℝ) T) := by
    intro s hs
    exact congrFun (hEq s hs.1 hs.2) x
  have heventually :
      (fun s => u s x) =ᶠ[nhds t] (fun s => U s x) :=
    Set.EqOn.eventuallyEq_of_mem hEqOn
      (isOpen_Ioo.mem_nhds ⟨ht0, htT⟩)
  change deriv (fun s : ℝ => u s x) t = deriv (fun s : ℝ => U s x) t
  exact Filter.EventuallyEq.deriv_eq heventually
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma intervalDomainLaplacian_eq_of_pointwise_eq
    {f g : intervalDomainPoint → ℝ}
    (hfg : ∀ x : intervalDomainPoint, f x = g x)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.inside) :
    intervalDomainLaplacian f x = intervalDomainLaplacian g x := by
  change deriv (fun y : ℝ => deriv (intervalDomainLift f) y) x.1 =
    deriv (fun y : ℝ => deriv (intervalDomainLift g) y) x.1
  exact Filter.EventuallyEq.deriv_eq
    (intervalDomainLift_deriv_eventuallyEq_of_pointwise_eq hfg hx)
end Chemotaxis.IntervalDomainExistence
end
end

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Choosing a ball inside `(0,T)`.**  If `τ ∈ Ioo 0 T` then there is a
positive radius `δ` with `Metric.ball τ δ ⊆ Ioo 0 T`.  This is the geometric
fact that makes the localization work: on this ball, every time is an interior
time, so the `.2.2.2.1` differentiability conjunct of
`intervalDomainClassicalRegularity` applies at *every* `s` in the ball, giving
the (D1) hypothesis of `intervalIntegral_hasDerivAt_time_of_local`. -/
theorem exists_ball_subset_Ioo
    {τ T : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) T := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  obtain ⟨δ, hδpos, hsub⟩ := Metric.isOpen_iff.mp hopen τ hτ
  exact ⟨δ, hδpos, hsub⟩
end Chemotaxis.IntervalUnderIntegralLeibniz
end
end

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A closed time-slab `[t−δ,t+δ] ⊆ (0,T)` together with the open ball, for a
positive radius `δ`. -/
theorem exists_closedSlab_subset
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T ∧
      Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
  obtain ⟨δ', hδ'pos, hsub'⟩ := exists_ball_subset_Ioo ht
  refine ⟨δ' / 2, by positivity, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (by linarith)) hsub'
  · intro x hx
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Set.mem_Icc] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainLpEnergy_eq_powerEnergy_of_pos
    {q t : ℝ} {u : ℝ → intervalDomain.Point → ℝ}
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomainLpEnergy q u t = intervalDomainPowerEnergy q u t := by
  unfold intervalDomainLpEnergy intervalDomainPowerEnergy
  change intervalDomainIntegral (fun x => |u t x| ^ q) = _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  simp [intervalDomainLift, hy, abs_of_pos (hpos ⟨y, hy⟩)]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainGlobalWellposed
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- From Lemma 3.1 monotonicity on `(0,t]` and initial sup-norm approach,
derive `supNorm(u t) <= supNorm u₀`. -/
 theorem supNorm_le_initial_of_Ioc_monotone_and_approach
    {u : ℝ → intervalDomain.Point → ℝ} {u₀ : intervalDomain.Point → ℝ}
    {t : ℝ} (ht_pos : 0 < t)
    (hmono : SupNormNonincreasingOn intervalDomain u (Set.Ioc (0 : ℝ) t))
    (happroach : ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ →
      intervalDomain.supNorm (u s) ≤ intervalDomain.supNorm u₀ + ε) :
    intervalDomain.supNorm (u t) ≤ intervalDomain.supNorm u₀ := by
  by_contra h_gt
  push Not at h_gt
  set gap := intervalDomain.supNorm (u t) - intervalDomain.supNorm u₀ with hgap_def
  have hgap_pos : 0 < gap := by linarith
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := happroach (gap / 2) (by linarith)
  set s := min (δ / 2) (t / 2) with hs_def
  have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
  have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs_le_t : s ≤ t :=
    le_of_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hs_in_Ioc : s ∈ Set.Ioc (0 : ℝ) t := ⟨hs_pos, hs_le_t⟩
  have ht_in_Ioc : t ∈ Set.Ioc (0 : ℝ) t := ⟨ht_pos, le_rfl⟩
  have h_mono := hmono s hs_in_Ioc t ht_in_Ioc hs_le_t
  have h_approach := hδ_bound s hs_pos hs_lt_δ
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Nonminimal branch sup-norm estimate from Lemma 3.1 plus the corrected
initial sup-norm approach field. -/
theorem nonminimal_supNorm_bound_of_corrected_initial_approach
    (p : CM2Params)
    (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {u₀ : intervalDomain.Point → ℝ} {T : ℝ} (hT : 0 < T)
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (happroach : ∀ ε > 0, ∃ δ > 0, δ ≤ T ∧ ∀ s, 0 < s → s < δ →
      intervalDomain.supNorm (u s) ≤ intervalDomain.supNorm u₀ + ε) :
    ∀ t, 0 < t → t < T →
      intervalDomain.supNorm (u t) ≤
        max (intervalDomain.supNorm u₀) ((p.a / p.b) ^ (1 / p.α)) := by
  intro t ht_pos ht_lt
  by_cases h_below :
      intervalDomain.supNorm (u t) ≤ (p.a / p.b) ^ (1 / p.α)
  · exact le_trans h_below (le_max_right _ _)
  · push Not at h_below
    have hL31 := Chemotaxis.Paper2.Lemma31Closure.Lemma_3_1_intervalDomain p
    have hmono :=
      (hL31 hχ).1 ha hb T hT u v hsol t ht_pos ht_lt h_below
    have h_le_init :=
      supNorm_le_initial_of_Ioc_monotone_and_approach ht_pos hmono
        (fun ε hε => by
          obtain ⟨δ, hδ_pos, _hδ_le, hδ_bound⟩ := happroach ε hε
          exact ⟨δ, hδ_pos, hδ_bound⟩)
    exact le_trans h_le_init (le_max_left _ _)
end Chemotaxis.Paper2.IntervalDomainGlobalWellposed
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem timeDeriv_isGenuine
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {x : intervalDomain.Point} (_hx : (x.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => u s x) (intervalDomain.timeDeriv u t x) t := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => u s x) t :=
    (hreg.2.1 x t ht).1.1
  simpa [intervalDomain, intervalDomainClassicalRegularity] using hdiff.hasDerivAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem power_hasDerivAt_interior
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
      (intervalDomainPowerDeriv q u s y) s := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  set x : intervalDomain.Point := ⟨y, hyIcc⟩ with hx
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r x := by
    intro r
    simp [intervalDomainLift, hyIcc, hx]
  have hslice := timeDeriv_isGenuine hsol (x := x) hy hs
  have hpow := hslice.rpow_const (p := q)
    (Or.inl (ne_of_gt (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)))
  have hfun : (fun r : ℝ => (intervalDomainLift (u r) y) ^ q) =
      fun r : ℝ => (u r x) ^ q := by
    funext r
    rw [hlift r]
  rw [hfun]
  unfold intervalDomainPowerDeriv
  rw [hlift s, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r x) from funext hlift]
  refine hpow.congr_deriv ?_
  change deriv (fun r : ℝ => u r x) s * q * u s x ^ (q - 1) =
    q * u s x ^ (q - 1) * deriv (fun r : ℝ => u r x) s
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem powerDeriv_continuousOn
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    ContinuousOn (Function.uncurry (intervalDomainPowerDeriv q u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hU := hsol.regularity.2.2.2.2.2.2.1
  have hUt := hsol.regularity.2.2.2.2.2.1.1
  have hne : ∀ z ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u z.1) z.2 ≠ 0 := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨ht, hx⟩
    let x : intervalDomain.Point := ⟨z.2, hx⟩
    have hpos : 0 < u z.1 x := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 x
    exact ne_of_gt (by simpa [intervalDomainLift, hx] using hpos)
  have hpow := hU.rpow_const (p := q - 1) (fun z hz => Or.inl (hne z hz))
  have hconst : ContinuousOn (fun _ : ℝ × ℝ => q)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_const
  have hprod := hconst.mul (hpow.mul hUt)
  refine hprod.congr ?_
  intro z hz
  simp [intervalDomainPowerDeriv, Function.uncurry]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem power_continuousOn_timeSlice
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.Icc (0 : ℝ) 1) := by
  have hU := intervalDomain_continuousOn_timeSlice
    hsol.regularity.2.2.2.2.2.2.1 ht
  exact hU.rpow_const (fun y hy => Or.inl (ne_of_gt (by
    let x : intervalDomain.Point := ⟨y, hy⟩
    have hpos : 0 < u t x := _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 x
    simpa [intervalDomainLift, hy] using hpos)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem powerEnergy_hasDerivAt
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) t := by
  obtain ⟨δ, hδ, hball, hIcc⟩ := exists_closedSlab_subset ht
  have hjoint := powerDeriv_continuousOn (q := q) hsol
  have hslab := hjoint.mono (Set.prod_mono hIcc (le_refl _))
  have hslice := intervalDomain_continuousOn_timeSlice hjoint ht
  have hF'_meas : AEStronglyMeasurable
      (intervalDomainPowerDeriv q u t) intervalDomainInteriorMeasure :=
    (hslice.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF_int : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact power_continuousOn_timeSlice (q := q) hsol ht
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun y => (intervalDomainLift (u s) y) ^ q)
        intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((power_continuousOn_timeSlice (q := q) hsol hs).mono
      Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨bound, hbound_int, h_bound⟩ :=
    exists_bound_of_continuousOn_slab hδ hslab
  have h_diff : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
          (intervalDomainPowerDeriv q u s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall (fun y hy s hs =>
      power_hasDerivAt_interior hsol hy (hball hs))
  exact intervalIntegral_hasDerivAt_time_of_local hδ hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomain_lp_diffusion_test_deriv_eq
    {params : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
        deriv (intervalDomainLift (u t)) y := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hclosed := (hsol.regularity.2.2.2.2.1 t ht).1
  by_cases hy0 : y = 0
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_zero (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.1]
    ring
  by_cases hy1 : y = 1
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_one (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.2]
    ring
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := by
    exact ⟨lt_of_le_of_ne hy.1 (fun h => hy0 h.symm),
      lt_of_le_of_ne hy.2 hy1⟩
  have hu_has :
      HasDerivAt (intervalDomainLift (u t))
        (deriv (intervalDomainLift (u t)) y) y :=
    hasDerivAt_of_contDiffOn_two_interior hclosed.1 hyIoo
  have hu_pos : 0 < intervalDomainLift (u t) y := by
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
    have hpos : 0 < u t (⟨y, hyIcc⟩ : intervalDomain.Point) :=
      hsol.u_pos_prime ht0 htT
    simpa [intervalDomainLift, hyIcc] using hpos
  have hpow0 :=
    hu_has.rpow_const (p := pExp - 1) (Or.inl (ne_of_gt hu_pos))
  have hpow :
      HasDerivAt (fun z => (intervalDomainLift (u t) z) ^ (pExp - 1))
        (deriv (intervalDomainLift (u t)) y *
          (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2)) y := by
    refine hpow0.congr_deriv ?_
    ring_nf
  have htest_eq :
      intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
        =ᶠ[𝓝 y]
      fun z => (intervalDomainLift (u t) z) ^ (pExp - 1) := by
    filter_upwards [Ioo_mem_nhds hyIoo.1 hyIoo.2] with z hz
    have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hz
    have hpos : 0 < u t (⟨z, hzIcc⟩ : intervalDomain.Point) :=
      hsol.u_pos_prime ht0 htT
    simp only [intervalDomainLift, intervalDomainLpDiffusionTest, dif_pos hzIcc,
      abs_of_pos hpos]
    calc
      u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 2) *
          u t (⟨z, hzIcc⟩ : intervalDomain.Point) =
        u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 2) *
          u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^
            ((pExp - 2) + 1) := by
          rw [Real.rpow_add hpos]
      _ = u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 1) := by
          congr 1
          ring
  have htest_has := hpow.congr_of_eventuallyEq htest_eq
  have hderiv_test :
      deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
        deriv (intervalDomainLift (u t)) y *
          (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) :=
    htest_has.deriv
  rw [hderiv_test]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomain_lp_weighted_gradient_dissipation_nonneg_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 ≤ intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpWeightedGradientDissipation
  change 0 ≤ intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_nonneg (by norm_num) (fun y hy => ?_)
  have hu_pos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    hsol.u_pos_prime ht0 htT
  simp only [intervalDomainLift, dif_pos hy, intervalDomain, intervalDomainGradNorm]
  exact mul_nonneg (Real.rpow_nonneg hu_pos.le _) (sq_nonneg _)
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On positive solution slices, the diffusion test with exponent `p/2 + 1`
is exactly the Moser power `u^(p/2)`. -/
theorem intervalDomainLpDiffusionTest_moser_power_lift_eq_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLift
        (fun x : intervalDomain.Point => (u t x) ^ (pExp / 2)) =
      intervalDomainLift
        (intervalDomainLpDiffusionTest (pExp / 2 + 1) u t) := by
  funext y
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · let x : intervalDomain.Point := ⟨y, hy⟩
    have hu_pos : 0 < u t x := hsol.u_pos_prime ht0 htT
    have hpow :
        (u t x) ^ (pExp / 2 + 1 - 2) * u t x =
          (u t x) ^ (pExp / 2) := by
      calc
        (u t x) ^ (pExp / 2 + 1 - 2) * u t x =
            (u t x) ^ (pExp / 2 + 1 - 2) * (u t x) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
        _ = (u t x) ^ ((pExp / 2 + 1 - 2) + 1) := by
              rw [Real.rpow_add hu_pos]
        _ = (u t x) ^ (pExp / 2) := by
              congr 1
              ring
    simp [intervalDomainLift, intervalDomainLpDiffusionTest, hy, x,
      abs_of_pos hu_pos, hpow]
  · simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise chain rule for the Moser power on the interval lift. -/
theorem intervalDomain_moser_power_deriv_eq_of_regularity
    {params : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv
        (intervalDomainLift
          (fun x : intervalDomain.Point => (u t x) ^ (pExp / 2))) y =
      (pExp / 2) * (intervalDomainLift (u t) y) ^ (pExp / 2 - 1) *
        deriv (intervalDomainLift (u t)) y := by
  have hfun :=
    intervalDomainLpDiffusionTest_moser_power_lift_eq_of_regularity
      (pExp := pExp) hsol ht0 htT
  rw [hfun]
  have htest :=
    intervalDomain_lp_diffusion_test_deriv_eq
      (pExp := pExp / 2 + 1) hsol ht0 htT hy
  rw [show pExp / 2 + 1 - 1 = pExp / 2 by ring,
    show pExp / 2 + 1 - 2 = pExp / 2 - 1 by ring] at htest
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htest
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise algebraic identity behind the Moser-gradient conversion. -/
theorem intervalDomain_moser_gradNorm_sq_eq_weighted_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T)
    (x : intervalDomain.Point) :
    (intervalDomain.gradNorm
        (fun y : intervalDomain.Point => (u t y) ^ (pExp / 2)) x) ^ 2 =
      (pExp / 2) ^ 2 *
        ((u t x) ^ (pExp - 2) *
          (intervalDomain.gradNorm (u t) x) ^ 2) := by
  let y : ℝ := x.1
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := x.2
  have hu_pos : 0 < u t x := hsol.u_pos_prime ht0 htT
  have hderiv :=
    intervalDomain_moser_power_deriv_eq_of_regularity
      (pExp := pExp) hsol ht0 htT hy
  have hpow : ((u t x) ^ (pExp / 2 - 1)) ^ 2 =
      (u t x) ^ (pExp - 2) := by
    calc
      ((u t x) ^ (pExp / 2 - 1)) ^ 2 =
          (u t x) ^ (pExp / 2 - 1) *
            (u t x) ^ (pExp / 2 - 1) := by
            ring
      _ = (u t x) ^ ((pExp / 2 - 1) + (pExp / 2 - 1)) := by
            rw [Real.rpow_add hu_pos]
      _ = (u t x) ^ (pExp - 2) := by
            congr 1
            ring
  change
    |deriv
      (intervalDomainLift
        (fun y : intervalDomain.Point => (u t y) ^ (pExp / 2))) x.1| ^ 2 =
      (pExp / 2) ^ 2 *
        ((u t x) ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x.1| ^ 2)
  rw [hderiv]
  have hlift : intervalDomainLift (u t) y = u t x :=
    intervalDomainLift_coe_apply (u t) x
  rw [hlift]
  calc
    |pExp / 2 * (u t x) ^ (pExp / 2 - 1) *
        deriv (intervalDomainLift (u t)) x.1| ^ 2 =
        (pExp / 2) ^ 2 *
          (((u t x) ^ (pExp / 2 - 1)) ^ 2 *
            |deriv (intervalDomainLift (u t)) x.1| ^ 2) := by
          rw [sq_abs, sq_abs (deriv (intervalDomainLift (u t)) x.1)]
          ring
    _ =
        (pExp / 2) ^ 2 *
          ((u t x) ^ (pExp - 2) *
            |deriv (intervalDomainLift (u t)) x.1| ^ 2) := by
          rw [hpow]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Integrated Moser-gradient identity on positive classical solution slices. -/
theorem intervalDomain_moser_gradient_integral_eq_weighted_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral
        (fun x =>
          (intervalDomain.gradNorm
            (fun y : intervalDomain.Point => (u t y) ^ (pExp / 2)) x) ^ 2) =
      (pExp / 2) ^ 2 *
        intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpWeightedGradientDissipation
  change intervalDomainIntegral _ = (pExp / 2) ^ 2 * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  let x : intervalDomain.Point := ⟨y, hy⟩
  have hpoint :=
    intervalDomain_moser_gradNorm_sq_eq_weighted_of_regularity
      (pExp := pExp) hsol ht0 htT x
  simpa [intervalDomainLift, hy, x] using hpoint
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On positive classical solution slices, the repository's absolute Lp energy
is the same as the plain `u^p` energy used in the statement layer. -/
theorem intervalDomainLpEnergy_eq_power_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpEnergy pExp u t =
      intervalDomain.integral (fun x => (u t x) ^ pExp) := by
  unfold intervalDomainLpEnergy
  change intervalDomainIntegral _ = intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  have hu_pos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    hsol.u_pos_prime ht0 htT
  simp [intervalDomainLift, hy, abs_of_pos hu_pos]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Local-in-time version of `intervalDomainLpEnergy_eq_power_of_regularity`,
used to transport the derivative from `|u|^p` to `u^p`. -/
theorem intervalDomainLpEnergy_eventuallyEq_power_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    (fun τ => intervalDomainLpEnergy pExp u τ) =ᶠ[nhds t]
      fun τ => intervalDomain.integral (fun x => (u τ x) ^ pExp) := by
  filter_upwards [Ioo_mem_nhds ht0 htT] with s hs
  exact intervalDomainLpEnergy_eq_power_of_regularity
    (pExp := pExp) hsol hs.1 hs.2
end Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverLaplacianTransfer
noncomputable section
open Chemotaxis.Paper2 Chemotaxis.PDE Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper2 (liftRepr clamp01 clamp01_continuous clamp01_mem clamp01_eq_self liftRepr_eq_on_Icc
  liftRepr_continuous cosineCoeffs_congr_on_Icc cosineCoeffs_liftRepr
  fourierCoeff_reflCircle_summable_of_repr solution_lift_pos source_contDiffOn_Icc
  source_deriv_endpoint_eq_zero source_deriv_tendsto_endpoint
  sourceCoeffQuadraticDecay_of_solution rpow_lipschitz_on_Icc_zeroM_of_one_le_gamma)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalCosineInversion (intervalCosine_hasSum_pointwise intervalCosineCoeff_summable_abs reflCircle)
open Chemotaxis.HeatKernelGradientEstimates (unitIntervalNeumannCosineCoeff)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Pointwise identity `deriv (resolverGradReal p u) y = intervalNeumannResolverRLap p u ⟨y,hy⟩`**
on `Icc 0 1`, under `SourceCoeffQuadraticDecay`.  Direct corollary of
`resolverGradReal_hasDerivAt_RLap`. -/
theorem deriv_resolverGradReal_eq_RLap
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun z : ℝ => resolverGradReal p u z) y =
      intervalNeumannResolverRLap p u ⟨y, hy⟩ :=
  (resolverGradReal_hasDerivAt_RLap hdecay hy).deriv
end
end Chemotaxis.IntervalResolverLaplacianTransfer
end

section
open MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology BigOperators
namespace Chemotaxis.IntervalResolverSpatialC2
noncomputable section
open Chemotaxis.PDE
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **`ContDiffOn` on `[0,1]`** for the resolver cosine series, the `Icc`-restricted
form of `resolverR_contDiff_two`. -/
theorem resolverR_contDiffOn_Icc
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u) :
    ContDiffOn ℝ 2
      (fun x : ℝ => ∑' k : ℕ,
        (intervalNeumannResolverCoeff p u k).re * cosineMode k x)
      (Set.Icc (0 : ℝ) 1) :=
  (resolverR_contDiff_two hdecay).contDiffOn
end
end Chemotaxis.IntervalResolverSpatialC2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (_root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem bddAbove_range_abs_diff_of_bddAbove
    {f g : intervalDomain.Point → ℝ}
    (hf : BddAbove (Set.range (fun x => |f x|)))
    (hg : BddAbove (Set.range (fun x => |g x|))) :
    BddAbove (Set.range (fun x => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub (f x) (g x)).trans
    (add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩))
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE (intervalNeumannResolverWeight intervalNeumannResolverWeight_nonneg)
open Chemotaxis.IntervalResolverSpatialC2 (resolverWeight_summable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Local target-time differentiation of a resolver-weighted cosine series.

On an open preconnected time set `I`, assume each coefficient `a · k` has
derivative `adot · k`, while coefficient values and derivatives have bounds
uniform in `k` and time.  Summability of the resolver weights then gives
termwise differentiation at every target time in `I`.

The constants need not be separately assumed nonnegative: the proof uses
`|A|` and `|D|` as summable majorants. -/
theorem resolverWeightedCosineSeries_hasDerivAt_of_local_uniform
    (p : CM2Params) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_preconnected : IsPreconnected I)
    {a adot : ℝ → ℕ → ℝ} {A D : ℝ}
    (ha_deriv : ∀ k s, s ∈ I →
      HasDerivAt (fun r : ℝ => a r k) (adot s k) s)
    (ha_bound : ∀ s ∈ I, ∀ k, |a s k| ≤ A)
    (hadot_bound : ∀ s ∈ I, ∀ k, |adot s k| ≤ D)
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∑' k : ℕ,
        a s k * intervalNeumannResolverWeight p k * cosineMode k x)
      (∑' k : ℕ,
        adot t k * intervalNeumannResolverWeight p k * cosineMode k x)
      t := by
  let derivMajorant : ℕ → ℝ := fun k =>
    |D| * intervalNeumannResolverWeight p k
  have hderivMajorant : Summable derivMajorant := by
    simpa [derivMajorant] using
      (resolverWeight_summable p).mul_left |D|
  have hterm_deriv : ∀ k s, s ∈ I →
      HasDerivAt
        (fun r : ℝ =>
          a r k * intervalNeumannResolverWeight p k * cosineMode k x)
        (adot s k * intervalNeumannResolverWeight p k * cosineMode k x) s := by
    intro k s hs
    simpa only [mul_assoc] using
      (ha_deriv k s hs).mul_const
        (intervalNeumannResolverWeight p k * cosineMode k x)
  have hterm_deriv_bound : ∀ k s, s ∈ I →
      ‖adot s k * intervalNeumannResolverWeight p k * cosineMode k x‖ ≤
        derivMajorant k := by
    intro k s hs
    rw [Real.norm_eq_abs]
    have hweight : 0 ≤ intervalNeumannResolverWeight p k :=
      intervalNeumannResolverWeight_nonneg p k
    have hDk : |adot s k| ≤ |D| :=
      (hadot_bound s hs k).trans (le_abs_self D)
    have hcos : |cosineMode k x| ≤ 1 := by
      unfold cosineMode
      exact Real.abs_cos_le_one _
    calc
      |adot s k * intervalNeumannResolverWeight p k * cosineMode k x|
          = |adot s k| * intervalNeumannResolverWeight p k *
              |cosineMode k x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hweight]
      _ ≤ |D| * intervalNeumannResolverWeight p k * 1 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hDk hweight) hcos
            (abs_nonneg _) (mul_nonneg (abs_nonneg D) hweight)
      _ = derivMajorant k := by simp [derivMajorant]
  have hvalue_summable : Summable (fun k : ℕ =>
      a t k * intervalNeumannResolverWeight p k * cosineMode k x) := by
    apply Summable.of_norm_bounded
      (g := fun k : ℕ => |A| * intervalNeumannResolverWeight p k)
      ((resolverWeight_summable p).mul_left |A|)
    intro k
    rw [Real.norm_eq_abs]
    have hweight : 0 ≤ intervalNeumannResolverWeight p k :=
      intervalNeumannResolverWeight_nonneg p k
    have hAk : |a t k| ≤ |A| :=
      (ha_bound t ht k).trans (le_abs_self A)
    have hcos : |cosineMode k x| ≤ 1 := by
      unfold cosineMode
      exact Real.abs_cos_le_one _
    calc
      |a t k * intervalNeumannResolverWeight p k * cosineMode k x|
          = |a t k| * intervalNeumannResolverWeight p k *
              |cosineMode k x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hweight]
      _ ≤ |A| * intervalNeumannResolverWeight p k * 1 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hAk hweight) hcos
            (abs_nonneg _) (mul_nonneg (abs_nonneg A) hweight)
      _ = |A| * intervalNeumannResolverWeight p k := by ring
  exact hasDerivAt_tsum_of_isPreconnected
    hderivMajorant hI_open hI_preconnected
    hterm_deriv hterm_deriv_bound ht hvalue_summable ht
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of a resolver-weighted cosine series on a time-space slab.

Each coefficient is only required to be continuous on the supplied time set
`I`; a single bound uniform in time and mode yields the Weierstrass majorant
`|A| * resolverWeight k`. -/
theorem resolverWeightedCosineSeries_continuousOn_prod_Icc
    (p : CM2Params) {I : Set ℝ} {a : ℝ → ℕ → ℝ} {A : ℝ}
    (ha_cont : ∀ k, ContinuousOn (fun s : ℝ => a s k) I)
    (ha_bound : ∀ s ∈ I, ∀ k, |a s k| ≤ A) :
    ContinuousOn
      (fun q : ℝ × ℝ => ∑' k : ℕ,
        a q.1 k * intervalNeumannResolverWeight p k * cosineMode k q.2)
      (I ×ˢ Set.Icc (0 : ℝ) 1) := by
  apply continuousOn_tsum
  · intro k
    have htime : ContinuousOn (fun q : ℝ × ℝ => a q.1 k)
        (I ×ˢ Set.Icc (0 : ℝ) 1) :=
      (ha_cont k).comp continuous_fst.continuousOn
        (fun q hq => (Set.mem_prod.mp hq).1)
    have hcos : Continuous (fun q : ℝ × ℝ => cosineMode k q.2) := by
      unfold cosineMode
      fun_prop
    exact (htime.mul continuousOn_const).mul hcos.continuousOn
  · exact (resolverWeight_summable p).mul_left |A|
  · intro k q hq
    obtain ⟨ht, _hx⟩ := Set.mem_prod.mp hq
    rw [Real.norm_eq_abs]
    have hweight : 0 ≤ intervalNeumannResolverWeight p k :=
      intervalNeumannResolverWeight_nonneg p k
    have hAk : |a q.1 k| ≤ |A| :=
      (ha_bound q.1 ht k).trans (le_abs_self A)
    have hcos : |cosineMode k q.2| ≤ 1 := by
      unfold cosineMode
      exact Real.abs_cos_le_one _
    calc
      |a q.1 k * intervalNeumannResolverWeight p k * cosineMode k q.2|
          = |a q.1 k| * intervalNeumannResolverWeight p k *
              |cosineMode k q.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hweight]
      _ ≤ |A| * intervalNeumannResolverWeight p k * 1 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hAk hweight) hcos
            (abs_nonneg _) (mul_nonneg (abs_nonneg A) hweight)
      _ = |A| * intervalNeumannResolverWeight p k := by ring
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomain_crossDiffusionBootstrapEstimate_sharp
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hbeta : 1 ≤ p.β) :
    CrossDiffusionBootstrapEstimate intervalDomain p T p.γ u v := by
  intro eps heps pExp hpExp
  exact ⟨intervalDomainSharpCrossDiffusionConstant p pExp eps,
    intervalDomain_crossDiffusionBootstrapEstimate_sharp_explicit
      hsol hbeta heps hpExp⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lpEnergy_eq_lift_power_of_solution
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpEnergy q u t =
      ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ q := by
  rw [intervalDomainLpEnergy_eq_powerEnergy_of_pos
    (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT x)]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lpEnergy_hasDerivAt_of_solution
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (fun s => intervalDomainLpEnergy q u s)
      (deriv (fun s => intervalDomainLpEnergy q u s) t) t := by
  have hpow := powerEnergy_hasDerivAt (q := q) hsol ⟨ht0, htT⟩
  have heq : (fun s => intervalDomainLpEnergy q u s) =ᶠ[nhds t]
      fun s => intervalDomainPowerEnergy q u s := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with s hs
    exact intervalDomainLpEnergy_eq_powerEnergy_of_pos
      (fun x => _root_.Chemotaxis.Paper2.IntervalDomainM.u_pos hsol hs.1 hs.2 x)
  exact (heq.hasDerivAt_iff.mpr hpow).differentiableAt.hasDerivAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The power-of-two terminal exponents used by the finite descent are
cofinal.  In particular, one can choose a terminal exponent above any fixed
threshold while retaining the exact algebraic form required by the descent. -/
theorem exists_slow_descent_exponent_above
    {p : CM2Params} (hm1 : p.m < 1) (threshold : ℝ) :
    ∃ steps : ℕ, ∃ pExp : ℝ,
      pExp = (2 : ℝ) ^ (steps + 1) * (1 - p.m) ∧ threshold < pExp := by
  have hc : 0 < 1 - p.m := by linarith
  obtain ⟨steps, hsteps⟩ :=
    pow_unbounded_of_one_lt (threshold / (1 - p.m))
      (by norm_num : (1 : ℝ) < 2)
  refine ⟨steps, (2 : ℝ) ^ (steps + 1) * (1 - p.m), rfl, ?_⟩
  have hmul := mul_lt_mul_of_pos_right hsteps hc
  have hcancel : threshold / (1 - p.m) * (1 - p.m) = threshold := by
    field_simp [ne_of_gt hc]
  rw [hcancel] at hmul
  rw [pow_succ]
  have hpowpos : 0 < (2 : ℝ) ^ steps := by positivity
  nlinarith
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The printed critical threshold leaves a nonempty interval of admissible
seed exponents above the Corollary 2.1 threshold. -/
theorem exists_critical_seed_exponent
    (p : CM2Params) (hbeta : 1 ≤ p.β)
    (hchi : 0 < p.χ₀) (hthreshold : p.χ₀ < chiBeta p) :
    ∃ pExp : ℝ,
      max 1 (p.γ * (p.N : ℝ) / 2) < pExp ∧
        pExp < (2 * p.β - 1) / p.χ₀ := by
  let eta : ℝ := 2 * p.β - 1
  let q : ℝ := p.γ * (p.N : ℝ)
  let d : ℝ := max 2 q
  have heta : 0 < eta := by dsimp [eta]; linarith
  have hq : 0 < q := by
    dsimp [q]
    exact mul_pos p.hγ (by exact_mod_cast p.hN)
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hthreshold' : p.χ₀ < 2 * eta / d := by
    simpa [chiBeta, eta, q, d] using hthreshold
  have hchid : p.χ₀ * d < 2 * eta :=
    (lt_div_iff₀ hd).mp hthreshold'
  have hdhalf : d / 2 < eta / p.χ₀ := by
    rw [div_lt_div_iff₀ (by norm_num) hchi]
    nlinarith
  have hmaxeq : d / 2 = max 1 (q / 2) := by
    by_cases hq2 : q ≤ 2
    · have hdEq : d = 2 := by simp [d, max_eq_left hq2]
      have hqhalf : q / 2 ≤ 1 := by linarith
      rw [hdEq, max_eq_left hqhalf]
      norm_num
    · have h2q : 2 ≤ q := (lt_of_not_ge hq2).le
      have hdEq : d = q := by simp [d, max_eq_right h2q]
      have hqhalf : 1 ≤ q / 2 := by linarith
      rw [hdEq, max_eq_right hqhalf]
  let lower : ℝ := max 1 (q / 2)
  let upper : ℝ := eta / p.χ₀
  let pExp : ℝ := (lower + upper) / 2
  have hlu : lower < upper := by
    dsimp [lower, upper]
    rw [← hmaxeq]
    exact hdhalf
  refine ⟨pExp, ?_, ?_⟩
  · dsimp [pExp]
    dsimp [lower, q]
    linarith
  · dsimp [pExp]
    dsimp [upper, eta]
    dsimp [lower, q] at hlu
    linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A faithful critical solution with positive sensitivity has an `L^p` seed
strictly above the bootstrap threshold. -/
theorem exists_high_critical_lp_power_bounded_before
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm : p.m = 1)
    (hchi : 0 < p.χ₀) (hthreshold : p.χ₀ < chiBeta p) :
    ∃ pExp : ℝ,
      max 1 (p.γ * (p.N : ℝ) / 2) < pExp ∧
        LpPowerBoundedBefore intervalDomainM pExp T u := by
  obtain ⟨pExp, hpLower, hpUpper⟩ :=
    exists_critical_seed_exponent p hbeta hchi hthreshold
  have hp : 1 < pExp := lt_of_le_of_lt (le_max_left _ _) hpLower
  have hp0 : 0 < pExp := lt_trans zero_lt_one hp
  have hupper : p.χ₀ < (2 * p.β - 1) / pExp := by
    rw [lt_div_iff₀ hp0]
    have hmul := (lt_div_iff₀ hchi).mp hpUpper
    nlinarith
  refine ⟨pExp, hpLower, ?_⟩
  exact critical_lp_power_bounded_before
    hguard hu₀ hsol htrace hbeta hm hchi hp hupper
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At `m = 1`, a faithful classical solution is a classical solution for the
legacy linear-flux interval domain. -/
theorem classicalSolution_intervalDomain_of_m_eq_one
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hm : p.m = 1)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    IsPaper2ClassicalSolution intervalDomain p T u v := by
  have hsimpa := hsol;
  simp only [IsPaper2ClassicalSolution, intervalDomainM, mem_Ioo, unitInterval.coe_pos,
             unitInterval.coe_lt_one, intervalDomainChemotaxisDivM, hm, Real.rpow_one,
               Icc.coe_eq_zero, Icc.coe_eq_one, intervalDomain,
                 intervalDomainChemotaxisDiv] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open Filter Set
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMChiNonposBound
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainGlobalWellposed
open Chemotaxis.Paper2.Lemma31Closure
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The maximum-principle branch with zero linear growth and arbitrary
nonnegative damping.  This is the missing `a = 0`, `b > 0` companion to
`lemma31_zero`. -/
theorem lemma31_zero_growth_intervalDomainM
    {p : CM2Params} (hchi : p.χ₀ ≤ 0) (ha : p.a = 0) (hm : p.m = 1)
    {T : ℝ} (_hT : 0 < T) {u v : ℝ → intervalDomainPoint → ℝ}
    (hsolM : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    SupNormNonincreasingOn intervalDomainM u (Ioo (0 : ℝ) T) := by
  have hsol : IsPaper2ClassicalSolution intervalDomain p T u v :=
    classicalSolution_intervalDomain_of_m_eq_one hm hsolM
  have hlegacy : SupNormNonincreasingOn intervalDomain u (Ioo (0 : ℝ) T) := by
    refine supNorm_nonincr_core hsol ?_
    intro s hs xs hxs hargmax
    have hmax : ∀ y, u s y ≤ u s ⟨xs, hxs⟩ := by
      intro y
      have hcontU : ContinuousOn (intervalDomainLift (u s)) (Icc (0 : ℝ) 1) := by
        obtain ⟨_, _, _, _, hClosed, _, _⟩ := hsol.regularity
        exact (hClosed s hs).1.1.continuousOn
      have hbdd : BddAbove (intervalDomainLift (u s) '' Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image_of_continuousOn hcontU).bddAbove
      have huy : u s y = intervalDomainLift (u s) y.1 := by
        rw [intervalDomainLift,
          dif_pos (show (y.1 : ℝ) ∈ Icc (0 : ℝ) 1 from y.2)]
      have huq : u s ⟨xs, hxs⟩ = intervalDomainLift (u s) xs := by
        rw [intervalDomainLift, dif_pos hxs]
      rw [huy, huq, hargmax]
      exact le_csSup hbdd (Set.mem_image_of_mem _ y.2)
    have hsl := max_point_slope_bound hchi hsol hs.1 hs.2 hmax
    have htd : intervalDomain.timeDeriv u s ⟨xs, hxs⟩ =
        deriv (fun r => intervalDomainLift (u r) xs) s := by
      change deriv (fun r => u r ⟨xs, hxs⟩) s =
        deriv (fun r => intervalDomainLift (u r) xs) s
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos hxs]
    rw [htd, ha] at hsl
    have hu : 0 ≤ intervalDomainLift (u s) xs := by
      rw [intervalDomainLift, dif_pos hxs]
      exact (hsol.u_pos_prime hs.1 hs.2).le
    have hdamp : 0 ≤ p.b * intervalDomainLift (u s) xs ^ p.α :=
      mul_nonneg p.hb (Real.rpow_nonneg hu _)
    nlinarith
  exact hlegacy
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Monotonicity on `(0,T)` plus the initial trace gives the initial supremum
as a pointwise-in-time upper bound. -/
theorem zero_growth_supNorm_le_initial
    {p : CM2Params} (hchi : p.χ₀ ≤ 0) (ha : p.a = 0) (hm : p.m = 1)
    {u₀ : intervalDomainPoint → ℝ} (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    {T : ℝ} (hT : 0 < T) {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ∀ t, 0 < t → t < T → intervalDomainM.supNorm (u t) ≤ intervalDomainM.supNorm u₀ := by
  have hmono := lemma31_zero_growth_intervalDomainM hchi ha hm hT hsol
  have hu₀posI : PositiveInitialDatum intervalDomain u₀ := by
    exact hu₀
  have htraceI : InitialTrace intervalDomain u₀ u := by
    exact htrace
  have hsolI : IsPaper2ClassicalSolution intervalDomain p T u v :=
    classicalSolution_intervalDomain_of_m_eq_one hm hsol
  have happroach : ∀ ε > 0, ∃ δ > 0, δ ≤ T ∧ ∀ s, 0 < s → s < δ →
      intervalDomain.supNorm (u s) ≤ intervalDomain.supNorm u₀ + ε := by
    intro ε hε
    exact Chemotaxis.IntervalDomainExistence.initialSupNormApproach_intervalDomain
      p u₀ hu₀posI hu₀posI.admissible.1 hT hsolI htraceI hε
  intro t ht0 htT
  by_contra hnot
  push Not at hnot
  let gap : ℝ := intervalDomainM.supNorm (u t) - intervalDomainM.supNorm u₀
  have hgap : 0 < gap := by linarith
  obtain ⟨δ, hδ, _hδT, hδbound⟩ := happroach (gap / 2) (half_pos hgap)
  let s : ℝ := min (δ / 2) (t / 2)
  have hs0 : 0 < s := lt_min (half_pos hδ) (half_pos ht0)
  have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hst : s < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsT : s < T := hst.trans htT
  have hstmono := hmono s ⟨hs0, hsT⟩ t ⟨ht0, htT⟩ hst.le
  have hsbound := hδbound s hs0 hsδ
  have hsboundM : intervalDomainM.supNorm (u s) ≤
      intervalDomainM.supNorm u₀ + gap / 2 := by
    simpa [intervalDomainM, intervalDomain] using hsbound
  dsimp [gap] at hgap
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Under the corrected parameter guard, every nonpositive-sensitivity
critical solution obeys one explicit horizon-independent supremum bound. -/
theorem nonpos_guard_supNorm_bound
    {p : CM2Params} (hguard : p.a = 0 ∨ 0 < p.b)
    (hchi : p.χ₀ ≤ 0) (hm : p.m = 1)
    {u₀ : intervalDomainPoint → ℝ} (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    {T : ℝ} (hT : 0 < T) {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ∀ t, 0 < t → t < T →
      intervalDomainM.supNorm (u t) ≤
        max (intervalDomainM.supNorm u₀) ((p.a / p.b) ^ (1 / p.α)) := by
  rcases hguard with ha | hb
  · intro t ht0 htT
    exact (zero_growth_supNorm_le_initial hchi ha hm hu₀ hT hsol htrace
      t ht0 htT).trans (le_max_left _ _)
  · rcases eq_or_lt_of_le p.ha with ha | ha
    · intro t ht0 htT
      exact (zero_growth_supNorm_le_initial hchi ha.symm hm hu₀ hT hsol htrace
        t ht0 htT).trans (le_max_left _ _)
    · have hu₀posI : PositiveInitialDatum intervalDomain u₀ := by
        exact hu₀
      have htraceI : InitialTrace intervalDomain u₀ u := by
        exact htrace
      have hsolI : IsPaper2ClassicalSolution intervalDomain p T u v :=
        classicalSolution_intervalDomain_of_m_eq_one hm hsol
      have happroach : ∀ ε > 0, ∃ δ > 0, δ ≤ T ∧ ∀ s, 0 < s → s < δ →
          intervalDomain.supNorm (u s) ≤ intervalDomain.supNorm u₀ + ε := by
        intro ε hε
        exact Chemotaxis.IntervalDomainExistence.initialSupNormApproach_intervalDomain
          p u₀ hu₀posI hu₀posI.admissible.1 hT hsolI htraceI hε
      simpa [intervalDomainM, intervalDomain] using
        (nonminimal_supNorm_bound_of_corrected_initial_approach
          p hchi ha hb hT hsolI happroach)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem critical_bounded_before_nonpos
    {p : CM2Params} (hguard : p.a = 0 ∨ 0 < p.b)
    (hchi : p.χ₀ ≤ 0) (hm : p.m = 1)
    {u₀ : intervalDomainPoint → ℝ} (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  refine ⟨max (intervalDomainM.supNorm u₀) ((p.a / p.b) ^ (1 / p.α)), ?_⟩
  exact nonpos_guard_supNorm_bound hguard hchi hm hu₀ hsol.1 hsol htrace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem critical_bounded_global_nonpos
    {p : CM2Params} (hguard : p.a = 0 ∨ 0 < p.b)
    (hchi : p.χ₀ ≤ 0) (hm : p.m = 1)
    {u₀ : intervalDomainPoint → ℝ} (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    IsPaper2Bounded intervalDomainM u := by
  apply IsPaper2Bounded.of_forall_ge_supNorm_le (T := 1)
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t < T := by dsimp [T]; linarith
    exact nonpos_guard_supNorm_bound hguard hchi hm hu₀ hT
      (hglobal.classical hT) htrace t ht0 htT
end Chemotaxis.Paper2.IntervalDomainMChiNonposBound
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The printed critical threshold supplies a horizon-independent seed power
strictly above the finite-dimensional bootstrap threshold. -/
theorem exists_high_critical_lp_power_bounded_global
    {p : CM2Params}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm : p.m = 1)
    (hchi : 0 < p.χ₀) (hthreshold : p.χ₀ < chiBeta p) :
    ∃ pExp : ℝ,
      max 1 (p.γ * (p.N : ℝ) / 2) < pExp ∧
        ∃ C, ∀ t, 0 < t →
          intervalDomainM.integral (fun x => (u t x) ^ pExp) ≤ C := by
  obtain ⟨pExp, hpLower, hpUpper⟩ :=
    exists_critical_seed_exponent p hbeta hchi hthreshold
  have hp : 1 < pExp := lt_of_le_of_lt (le_max_left _ _) hpLower
  have hp0 : 0 < pExp := lt_trans zero_lt_one hp
  have hupper : p.χ₀ < (2 * p.β - 1) / pExp := by
    rw [lt_div_iff₀ hp0]
    have hmul := (lt_div_iff₀ hchi).mp hpUpper
    nlinarith
  exact ⟨pExp, hpLower,
    critical_lp_power_bounded_global
      hguard hu₀ hglobal htrace hbeta hm hchi hp hupper⟩
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The concrete bootstrap energy inequality plus the correct seed-relative
Agmon estimate gives a positive linear damping coefficient at every exponent
above the seed. -/
theorem critical_bootstrap_linear_damping
    {p : CM2Params} {T rho p0 pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hcross : CrossDiffusionBootstrapEstimate intervalDomain p T rho u v)
    (hboot : AbstractLpBootstrapHypothesis intervalDomain u
      (p.N : ℝ) T rho p0)
    (hpExp : p0 ≤ pExp) :
    ∃ B > 0, ∃ D, ∀ t, 0 < t → t < T →
      (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        B * intervalDomainLpEnergy pExp u t ≤ D := by
  have henergy :=
    intervalDomain_LpBootstrapEnergyInequality_of_regularity hsol hcross hboot
  have hinterp :=
    agmonAbsorbedInterpolationBefore_of_classical_of_lp_bootstrap hsol hboot
  obtain ⟨A, hA, B, hB, K, hK, L, hfull⟩ := henergy pExp hpExp
  let eps : ℝ := A / (2 * K)
  have heps : 0 < eps := by
    dsimp [eps]
    positivity
  obtain ⟨Ceps, hCeps⟩ := hinterp pExp hpExp eps heps
  refine ⟨B, hB, K * Ceps + L, ?_⟩
  intro t ht0 htT
  let G : ℝ := intervalDomain.integral (fun x =>
    (intervalDomain.gradNorm
      (fun y => (u t y) ^ (pExp / 2)) x) ^ 2)
  let E : ℝ := intervalDomainLpEnergy pExp u t
  let Z : ℝ := intervalDomain.integral (fun x => (u t x) ^ (pExp + rho))
  have hfull_t := hfull t ht0 htT
  have hinterp_t : Z ≤ eps * G + Ceps := by
    simpa [Z, G] using hCeps t ht0 htT
  have hG : 0 ≤ G := by
    dsimp [G]
    rw [intervalDomain_moser_gradient_integral_eq_weighted_of_regularity
      (params := p) (T := T) (pExp := pExp)
      (u := u) (v := v) hsol ht0 htT]
    exact mul_nonneg (sq_nonneg _) <|
      intervalDomain_lp_weighted_gradient_dissipation_nonneg_of_regularity
        (pExp := pExp) hsol ht0 htT
  have hscaled : K * Z ≤ K * (eps * G + Ceps) :=
    mul_le_mul_of_nonneg_left hinterp_t hK.le
  have hKe : K * eps = A / 2 := by
    dsimp [eps]
    field_simp [ne_of_gt hK]
  have hscaled' : K * Z ≤ (A / 2) * G + K * Ceps := by
    calc
      K * Z ≤ K * (eps * G + Ceps) := hscaled
      _ = (A / 2) * G + K * Ceps := by
        rw [mul_add, ← mul_assoc, hKe]
  have hEnergyEq :=
    intervalDomainLpEnergy_eq_power_of_regularity
      (pExp := pExp) hsol ht0 htT
  have hDerivEq :
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) t =
        deriv (fun τ => intervalDomain.integral (fun x => (u τ x) ^ pExp)) t :=
    (intervalDomainLpEnergy_eventuallyEq_power_of_regularity
      (pExp := pExp) hsol ht0 htT).deriv_eq
  rw [← hDerivEq, ← hEnergyEq] at hfull_t
  dsimp [G, E, Z] at hfull_t hscaled' ⊢
  nlinarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A critical positive-sensitivity seed controls every larger finite power.
This is the paper's finite-exponent bootstrap, closed without the repository's
obsolete dissipation-drop interface. -/
theorem critical_lp_power_bounded_before_positive_of_seed
    {p : CM2Params} {T p0 pExp : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hm : p.m = 1) (hbeta : 1 ≤ p.β)
    (hp0 : max 1 (p.γ * (p.N : ℝ) / 2) < p0)
    (hseed : LpPowerBoundedBefore intervalDomainM p0 T u)
    (hpExp : p0 ≤ pExp) :
    LpPowerBoundedBefore intervalDomainM pExp T u := by
  have hsol' : IsPaper2ClassicalSolution intervalDomain p T u v :=
    classicalSolution_intervalDomain_of_m_eq_one hm hsol
  have hcross : CrossDiffusionBootstrapEstimate intervalDomain p T p.γ u v :=
    intervalDomain_crossDiffusionBootstrapEstimate_sharp hsol' hbeta
  have hseed' : LpPowerBoundedBefore intervalDomain p0 T u := by
    exact hseed
  have hboot : AbstractLpBootstrapHypothesis intervalDomain u
      (p.N : ℝ) T p.γ p0 :=
    ⟨p.hγ, hsol.1, hp0, hseed'⟩
  obtain ⟨B, hB, D, hdamp⟩ :=
    critical_bootstrap_linear_damping hsol' hcross hboot hpExp
  have hp0_one : 1 < p0 := lt_of_le_of_lt (le_max_left _ _) hp0
  have hp : 1 < pExp := lt_of_lt_of_le hp0_one hpExp
  exact lp_power_bounded_before_of_linear_damping
    hu₀ hsol htrace hp hB hdamp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Under the critical small-sensitivity condition there is a uniformly
bounded power strictly above both one and the signal exponent `gamma`. -/
theorem exists_critical_lp_above_gamma
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm : p.m = 1)
    (hchi : 0 < p.χ₀) (hthreshold : p.χ₀ < chiBeta p) :
    ∃ pExp : ℝ, max 1 p.γ < pExp ∧
      LpPowerBoundedBefore intervalDomainM pExp T u := by
  obtain ⟨p0, hp0, hseed⟩ :=
    exists_high_critical_lp_power_bounded_before
      hguard hu₀ hsol htrace hbeta hm hchi hthreshold
  let pExp : ℝ := p0 + p.γ
  have hp0_one : 1 < p0 := lt_of_le_of_lt (le_max_left _ _) hp0
  have hpExp : p0 ≤ pExp := by
    dsimp [pExp]
    linarith [p.hγ]
  have hpHigh : max 1 p.γ < pExp := by
    apply max_lt
    · dsimp [pExp]
      linarith [p.hγ]
    · dsimp [pExp]
      linarith [hp0_one]
  refine ⟨pExp, hpHigh, ?_⟩
  exact critical_lp_power_bounded_before_positive_of_seed
    hu₀ hsol htrace hm hbeta hp0 hseed hpExp
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A global linear damping inequality controls the target power after time
one.  No initial trace estimate is needed in this late-time reducer. -/
theorem lp_power_bounded_global_after_one_of_linear_damping
    {p : CM2Params} {pExp D : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hp : 1 < pExp)
    (hdamp : ∀ t, 0 < t →
      (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        intervalDomainLpEnergy pExp u t ≤ D) :
    ∃ C, ∀ t, 1 ≤ t →
      intervalDomainM.integral (fun x => (u t x) ^ pExp) ≤ C := by
  let E : ℝ → ℝ := fun s => intervalDomainLpEnergy pExp u s
  let K : ℝ := max 0 D
  have hDK : D ≤ K := le_max_right _ _
  have hsol2 : IsPaper2ClassicalSolution intervalDomainM p 2 u v :=
    hglobal.classical (by norm_num)
  let E1 : ℝ := E 1
  let C : ℝ := max K E1
  refine ⟨C, ?_⟩
  intro t ht1
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomainM p T u v :=
    hglobal.classical hT
  have hEcont : ContinuousOn E (Set.Ioo (0 : ℝ) T) := by
    intro s hs
    exact (lpEnergy_hasDerivAt_of_solution hsol hs.1 hs.2).continuousAt.continuousWithinAt
  have hEderiv : ∀ s ∈ Set.Ioo (0 : ℝ) T, K < E s →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt E d s := by
    intro s hs hKs
    have hD := hdamp s hs.1
    have hinv : 0 < 1 / pExp := one_div_pos.mpr (zero_lt_one.trans hp)
    refine ⟨deriv E s, ?_, ?_⟩
    · dsimp [E] at hD ⊢
      nlinarith
    · simpa [E] using lpEnergy_hasDerivAt_of_solution hsol hs.1 hs.2
  have hEt : E t ≤ C := by
    by_cases hle : E t ≤ K
    · exact hle.trans (le_max_left _ _)
    · push Not at hle
      rcases eq_or_lt_of_le ht1 with rfl | ht1lt
      · exact le_max_right _ _
      · have habove : ∀ s ∈ Set.Ioc (0 : ℝ) t, K < E s :=
          threshold_persists_below_of_hasDerivAt_nonpos
            ht0 htT hEcont hEderiv hle
        have hsubIoo : Set.Icc (1 : ℝ) t ⊆ Set.Ioo (0 : ℝ) T :=
          fun z hz => ⟨lt_of_lt_of_le zero_lt_one hz.1,
            lt_of_le_of_lt hz.2 htT⟩
        have hanti : AntitoneOn E (Set.Icc (1 : ℝ) t) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (hEcont.mono hsubIoo)
          · intro z hz
            rw [interior_Icc] at hz
            have hd := lpEnergy_hasDerivAt_of_solution (q := pExp) hsol
              (lt_trans zero_lt_one hz.1) (lt_trans hz.2 htT)
            exact hd.differentiableAt.differentiableWithinAt
          · intro z hz
            rw [interior_Icc] at hz
            have hzIoo : z ∈ Set.Ioo (0 : ℝ) T :=
              ⟨lt_trans zero_lt_one hz.1, lt_trans hz.2 htT⟩
            have hzIoc : z ∈ Set.Ioc (0 : ℝ) t :=
              ⟨lt_trans zero_lt_one hz.1, hz.2.le⟩
            obtain ⟨d, hd, hder⟩ := hEderiv z hzIoo (habove z hzIoc)
            rw [hder.deriv]
            exact hd
        exact (hanti (Set.left_mem_Icc.mpr ht1)
          (Set.right_mem_Icc.mpr ht1) ht1).trans (le_max_right _ _)
  have hdomain : intervalDomainM.integral (fun x => (u t x) ^ pExp) = E t := by
    change intervalDomain.integral (fun x => (u t x) ^ pExp) = E t
    rw [show E t = ∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ pExp by
      dsimp [E]
      exact lpEnergy_eq_lift_power_of_solution hsol ht0 htT]
    exact intervalDomain_integral_rpow_eq_lift_integral
  rw [hdomain]
  exact hEt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A global critical seed controls every larger finite power with one
horizon-independent constant. -/
theorem critical_lp_power_bounded_global_positive_of_seed
    {p : CM2Params} {p0 pExp C0 : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hm : p.m = 1) (hbeta : 1 ≤ p.β)
    (hp0 : max 1 (p.γ * (p.N : ℝ) / 2) < p0)
    (hseed : ∀ t, 0 < t →
      intervalDomainM.integral (fun x => (u t x) ^ p0) ≤ C0)
    (hpExp : p0 ≤ pExp) :
    ∃ C, ∀ t, 0 < t →
      intervalDomainM.integral (fun x => (u t x) ^ pExp) ≤ C := by
  obtain ⟨D, hdamp⟩ := critical_bootstrap_linear_damping_global
    hglobal hm hbeta hp0 hseed hpExp
  have hp0_one : 1 < p0 := lt_of_le_of_lt (le_max_left _ _) hp0
  have hp : 1 < pExp := hp0_one.trans_le hpExp
  obtain ⟨Clate, hlate⟩ :=
    lp_power_bounded_global_after_one_of_linear_damping hglobal hp hdamp
  have hsol2 : IsPaper2ClassicalSolution intervalDomainM p 2 u v :=
    hglobal.classical (by norm_num)
  have hseed2 : LpPowerBoundedBefore intervalDomainM p0 2 u :=
    ⟨C0, fun t ht0 _ht2 => hseed t ht0⟩
  obtain ⟨Cearly, hearly⟩ :=
    critical_lp_power_bounded_before_positive_of_seed
      hu₀ hsol2 htrace hm hbeta hp0 hseed2 hpExp
  refine ⟨max Cearly Clate, ?_⟩
  intro t ht0
  by_cases ht2 : t < 2
  · exact (hearly t ht0 ht2).trans (le_max_left _ _)
  · have ht1 : 1 ≤ t := by linarith
    exact (hlate t ht1).trans (le_max_right _ _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Under the critical small-sensitivity condition there is one globally
bounded power strictly above `gamma`. -/
theorem exists_critical_lp_above_gamma_global
    {p : CM2Params}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm : p.m = 1)
    (hchi : 0 < p.χ₀) (hthreshold : p.χ₀ < chiBeta p) :
    ∃ pExp : ℝ, max 1 p.γ < pExp ∧
      ∃ C, ∀ t, 0 < t →
        intervalDomainM.integral (fun x => (u t x) ^ pExp) ≤ C := by
  obtain ⟨p0, hp0, C0, hseed⟩ :=
    exists_high_critical_lp_power_bounded_global
      hguard hu₀ hglobal htrace hbeta hm hchi hthreshold
  let pExp : ℝ := p0 + p.γ
  have hpExp : p0 ≤ pExp := by dsimp [pExp]; linarith [p.hγ]
  have hp0_one : 1 < p0 := lt_of_le_of_lt (le_max_left _ _) hp0
  have hpHigh : max 1 p.γ < pExp := by
    apply max_lt
    · dsimp [pExp]
      linarith [p.hγ]
    · dsimp [pExp]
      linarith [hp0_one]
  exact ⟨pExp, hpHigh,
    critical_lp_power_bounded_global_positive_of_seed
      hu₀ hglobal htrace hm hbeta hp0 hseed hpExp⟩
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalMildSourceDecay
open Chemotaxis.IntervalResolverLaplacianTransfer
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.CosineSpectrum
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalCoupledRegularityBootstrap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Positivity of the concrete resolver from a nonnegative continuous slice. -/
theorem coupledChemical_nonneg
    (p : CM2Params) {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hu_nonneg :
      ∀ t, 0 < t → t < T → ∀ x : intervalDomainPoint, 0 ≤ u t x)
    (hu_cont : ∀ t, 0 < t → t < T → Continuous (u t))
    {t : ℝ} (ht : 0 < t) (htT : t < T) (x : intervalDomainPoint) :
    0 ≤ coupledChemicalConcentration p u t x := by
  unfold coupledChemicalConcentration
  have hw_cont : Continuous (u t) := hu_cont t ht htT
  have hw_nonneg : ∀ y : intervalDomainPoint, 0 ≤ u t y :=
    hu_nonneg t ht htT
  have hcont_on :
      ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict :
        Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift (u t)) =
          u t := by
      ext ⟨y, hy⟩
      simp [Set.domRestrict, intervalDomainLift, hy]
    rw [hrestrict]
    exact hw_cont
  have hcont_src :
      Continuous (fun y : intervalDomainPoint => p.ν * (u t y) ^ p.γ) :=
    continuous_const.mul (hw_cont.rpow_const (fun _ => Or.inr p.hγ.le))
  set clip : ℝ → intervalDomainPoint := fun y =>
    ⟨max 0 (min y 1), le_max_left 0 _,
      max_le (by norm_num) (min_le_right y 1)⟩
  have hclip_cont : Continuous clip :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_id.min continuous_const)) _
  set f : ℝ → ℝ :=
    (fun y : intervalDomainPoint => p.ν * (u t y) ^ p.γ) ∘ clip
  have hf_cont : Continuous f := hcont_src.comp hclip_cont
  have hf_nonneg : ∀ z, 0 ≤ f z := fun _ =>
    mul_nonneg p.hν.le (Real.rpow_nonneg (hw_nonneg _) _)
  have hf_coeff : ∀ k, cosineCoeffs f k =
      (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    intro k
    have hsrc_eq :
        (intervalNeumannResolverSourceCoeff p (u t) k).re =
          cosineCoeffs (fun y => p.ν * intervalDomainLift (u t) y ^ p.γ) k := by
      simp [cosineCoeffs, intervalNeumannResolverSourceCoeff,
        Complex.ofReal_re]
    rw [hsrc_eq]
    exact _root_.Chemotaxis.Paper2.cosineCoeffs_congr_on_Icc (fun y hy => by
      simp only [f, Function.comp, clip]
      have hclip_eq : max 0 (min y 1) = y := by
        rw [min_eq_left hy.2, max_eq_right hy.1]
      simp only [hclip_eq, intervalDomainLift, dif_pos hy]) k
  have ha_sq : Summable (fun k => (cosineCoeffs f k) ^ 2) := by
    have h := resolverSourceCoeff_re_sq_summable_of_continuousOn p hcont_on
    simp only [intervalNeumannResolverSourceCoeff_zero, sub_zero] at h
    exact h.congr (fun k => by rw [hf_coeff])
  exact intervalNeumannResolverR_nonneg_of_nonneg_source
    hf_cont hf_nonneg hf_coeff ha_sq x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Cosine source-value reconstruction for a closed `C²` positive slice. -/
theorem sourceValue_eq_powerSource_of_closedC2_neumann
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Icc (0 : ℝ) 1))
    (hN0 : Filter.Tendsto (deriv (intervalDomainLift u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : Filter.Tendsto (deriv (intervalDomainLift u))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift u x)
    (y : intervalDomainPoint) :
    intervalNeumannResolverSourceValue p u y =
      p.ν * intervalDomainLift u y.1 ^ p.γ := by
  classical
  set g : ℝ → ℝ := fun x => p.ν * intervalDomainLift u x ^ p.γ with hg
  have hC2g : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1) := by
    simpa [g] using powerSource_contDiffOn_Icc (p := p) hC2 hpos
  have hbc0 : deriv g 0 = 0 := by
    simpa [g] using
      powerSource_deriv_endpoint_eq_zero (p := p) (u := u) hpos (Or.inl rfl)
  have hbc1 : deriv g 1 = 0 := by
    simpa [g] using
      powerSource_deriv_endpoint_eq_zero (p := p) (u := u) hpos (Or.inr rfl)
  obtain ⟨htend0, htend1⟩ :=
    powerSource_deriv_tendsto_endpoint_of_neumann
      (p := p) (u := u) hC2 hpos hN0 hN1
  have hgC0 : ContinuousOn g (Set.Icc (0 : ℝ) 1) := hC2g.continuousOn
  set G : ℝ → ℝ := fun x => g (clamp01 x) with hGdef
  have hGcont : Continuous G := by
    refine continuousOn_univ.mp ?_
    refine hgC0.comp clamp01_continuous.continuousOn ?_
    intro x _; exact clamp01_mem x
  have hGeqOn : ∀ x ∈ Set.Icc (0 : ℝ) 1, G x = g x := by
    intro x hx
    change g (clamp01 x) = g x
    rw [clamp01_eq_self hx]
  have hGsum : Summable (fun n : ℤ => fourierCoeff (reflCircle G) n) :=
    fourierCoeff_reflCircle_summable_of_repr
      hGcont hC2g hGeqOn htend0 htend1 hbc0 hbc1
  have hcoeff_eq : ∀ k : ℕ,
      (intervalNeumannResolverSourceCoeff p u k).re = cosineCoeffs G k := by
    intro k
    have h1 : (intervalNeumannResolverSourceCoeff p u k).re =
        cosineCoeffs g k := by
      simp only [intervalNeumannResolverSourceCoeff, Complex.ofReal_re,
        cosineCoeffs, hg]
    rw [h1]
    exact _root_.Chemotaxis.Paper2.cosineCoeffs_congr_on_Icc (fun x hx => (hGeqOn x hx).symm) k
  set S : ℝ → ℝ := fun x =>
    ∑' k : ℕ, (intervalNeumannResolverSourceCoeff p u k).re *
      Real.cos ((k : ℝ) * Real.pi * x) with hSdef
  have habs : Summable fun k : ℕ => |cosineCoeffs G k| :=
    intervalCosineCoeff_summable_abs G hGcont hGsum
  have habs' :
      Summable fun k : ℕ => |(intervalNeumannResolverSourceCoeff p u k).re| := by
    refine habs.congr (fun k => ?_)
    rw [hcoeff_eq]
  have hScont : Continuous S := by
    refine continuous_tsum (fun k => ?_) habs' (fun k x => ?_)
    · exact continuous_const.mul (Real.continuous_cos.comp (by fun_prop))
    · rw [Real.norm_eq_abs, abs_mul]
      have hcos : |Real.cos ((k : ℝ) * Real.pi * x)| ≤ 1 :=
        Real.abs_cos_le_one _
      calc |(intervalNeumannResolverSourceCoeff p u k).re| *
              |Real.cos ((k : ℝ) * Real.pi * x)|
          ≤ |(intervalNeumannResolverSourceCoeff p u k).re| * 1 :=
            mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
        _ = |(intervalNeumannResolverSourceCoeff p u k).re| := mul_one _
  have hSeq_int : ∀ x ∈ Set.Ioo (0 : ℝ) 1, S x = g x := by
    intro x hx
    have hinv :
        HasSum (fun k => unitIntervalCosineMode k x * cosineCoeffs G k) (G x) :=
      intervalCosine_hasSum_pointwise G hGcont hx hGsum
    have hterm : ∀ k : ℕ,
        unitIntervalCosineMode k x * cosineCoeffs G k =
          (intervalNeumannResolverSourceCoeff p u k).re *
            Real.cos ((k : ℝ) * Real.pi * x) := by
      intro k
      rw [← hcoeff_eq k]
      unfold unitIntervalCosineMode
      ring
    have hinv' :
        HasSum
          (fun k => (intervalNeumannResolverSourceCoeff p u k).re *
            Real.cos ((k : ℝ) * Real.pi * x))
          (G x) :=
      hinv.congr_fun (fun k => (hterm k).symm)
    have hSx : S x = G x := hinv'.tsum_eq
    rw [hSx, hGeqOn x (Set.Ioo_subset_Icc_self hx)]
  have hSeq_closed : ∀ x ∈ Set.Icc (0 : ℝ) 1, S x = g x := by
    have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Ioo_subset_Icc_self
    have hts : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := hcl.ge
    have hEq : Set.EqOn S g (Set.Ioo (0 : ℝ) 1) := fun x hx => hSeq_int x hx
    have hclosed : Set.EqOn S g (Set.Icc (0 : ℝ) 1) :=
      hEq.of_subset_closure hScont.continuousOn hgC0 hsub hts
    intro x hx
    exact hclosed hx
  change S y.1 = g y.1
  exact hSeq_closed y.1 y.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Convert closed `C²` and endpoint derivative limits into the formal
`normalDeriv = 0` boundary statement. -/
theorem normalDeriv_zero_of_closedC2_neumann
    {w : intervalDomainPoint → ℝ}
    (hC2 : ContDiffOn ℝ 2 (intervalDomainLift w) (Set.Icc (0 : ℝ) 1))
    (hN0 : Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.boundary) :
    intervalDomain.normalDeriv w x = 0 := by
  change intervalDomainNormalDeriv w x = 0
  have hdiff : DifferentiableOn ℝ (intervalDomainLift w) (Set.Ioo (0 : ℝ) 1) :=
    (hC2.differentiableOn (by norm_num)).mono Set.Ioo_subset_Icc_self
  have hcont0 :
      ContinuousWithinAt (intervalDomainLift w) (Set.Ioo (0 : ℝ) 1) 0 :=
    (hC2.continuousOn 0 (by constructor <;> norm_num)).mono
      Set.Ioo_subset_Icc_self
  have hcont1 :
      ContinuousWithinAt (intervalDomainLift w) (Set.Ioo (0 : ℝ) 1) 1 :=
    (hC2.continuousOn 1 (by constructor <;> norm_num)).mono
      Set.Ioo_subset_Icc_self
  have hmem0 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num,
      fun z hz => ⟨hz.2, hz.1⟩⟩
  have hmem1 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, by norm_num,
      fun z hz => ⟨hz.1, hz.2⟩⟩
  rcases hx with h0 | h1
  · unfold intervalDomainNormalDeriv
    rw [if_pos h0]
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont0 hmem0 hN0).derivWithin
      (uniqueDiffWithinAt_Ici (0 : ℝ))
  · unfold intervalDomainNormalDeriv
    rw [if_neg (by rw [h1]; norm_num), if_pos h1]
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont1 hmem1 hN1).derivWithin
      (uniqueDiffWithinAt_Iic (1 : ℝ))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The resolver laplacian equals the `RLap` series on the open interval. -/
theorem resolver_laplacian_eq_RLap_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.inside) :
    intervalDomain.laplacian (intervalNeumannResolverR p u) x =
      intervalNeumannResolverRLap p u x := by
  change intervalDomainLaplacian (intervalNeumannResolverR p u) x =
    intervalNeumannResolverRLap p u x
  unfold intervalDomainLaplacian
  have hxIcc : x.1 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hloc :
      deriv (intervalDomainLift (intervalNeumannResolverR p u))
        =ᶠ[𝓝 x.1] resolverGradReal p u := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
    classical
    set S : ℝ → ℝ := fun z =>
      ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
        Real.cos ((k : ℝ) * Real.pi * z) with hS
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
    have hSderiv :
        HasDerivAt S (intervalNeumannResolverRGrad p u ⟨y, hyIcc⟩) y := by
      rw [hS]
      exact solution_resolver_grad_hasDerivAt_of_sourceDecay hdecay hyIcc
    have hEq : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        intervalDomainLift (intervalNeumannResolverR p u) z = S z := by
      intro z hz
      have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hz
      simp only [intervalDomainLift, hzIcc, dif_pos]
      rw [resolverR_apply_eq, hS]
    have hlocS : intervalDomainLift (intervalNeumannResolverR p u) =ᶠ[𝓝 y] S := by
      refine Filter.eventuallyEq_of_mem ?_ hEq
      exact IsOpen.mem_nhds isOpen_Ioo hy
    rw [hlocS.deriv_eq, hSderiv.deriv, resolverGradReal_eq p u ⟨y, hyIcc⟩]
  rw [hloc.deriv_eq]
  exact deriv_resolverGradReal_eq_RLap hdecay hxIcc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The concrete resolver has zero formal normal derivative on the boundary. -/
theorem resolver_normalDeriv_zero_of_sourceDecay
    {p : CM2Params} {u : intervalDomainPoint → ℝ}
    (hdecay : SourceCoeffQuadraticDecay p u)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomain.boundary) :
    intervalDomain.normalDeriv (intervalNeumannResolverR p u) x = 0 := by
  classical
  change intervalDomainNormalDeriv (intervalNeumannResolverR p u) x = 0
  set S : ℝ → ℝ := fun z =>
    ∑' k : ℕ, (intervalNeumannResolverCoeff p u k).re *
      Real.cos ((k : ℝ) * Real.pi * z) with hS
  have hS0 : HasDerivWithinAt S 0 (Set.Ici (0 : ℝ)) 0 := by
    have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have h := solution_resolver_grad_hasDerivAt_of_sourceDecay hdecay h0Icc
    have hgrad0 : intervalNeumannResolverRGrad p u ⟨0, h0Icc⟩ = 0 := by
      rw [resolverRGrad_apply_eq]
      have hzero :
          (fun k : ℕ => (intervalNeumannResolverCoeff p u k).re *
            (-((k : ℝ) * Real.pi) *
              Real.sin ((k : ℝ) * Real.pi * (0 : ℝ)))) =
            fun _ => (0 : ℝ) := by
        funext k
        simp
      rw [hzero, tsum_zero]
    have hderiv : HasDerivAt S 0 0 := by
      simpa [S] using h.congr_deriv hgrad0
    exact hderiv.hasDerivWithinAt
  have hS1 : HasDerivWithinAt S 0 (Set.Iic (1 : ℝ)) 1 := by
    have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have h := solution_resolver_grad_hasDerivAt_of_sourceDecay hdecay h1Icc
    have hgrad1 : intervalNeumannResolverRGrad p u ⟨1, h1Icc⟩ = 0 := by
      rw [resolverRGrad_apply_eq]
      have hzero :
          (fun k : ℕ => (intervalNeumannResolverCoeff p u k).re *
            (-((k : ℝ) * Real.pi) *
              Real.sin ((k : ℝ) * Real.pi * (1 : ℝ)))) =
            fun _ => (0 : ℝ) := by
        funext k
        have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using Real.sin_nat_mul_pi k
        simp [hsin]
      rw [hzero, tsum_zero]
    have hderiv : HasDerivAt S 0 1 := by
      simpa [S] using h.congr_deriv hgrad1
    exact hderiv.hasDerivWithinAt
  have hEq0 :
      intervalDomainLift (intervalNeumannResolverR p u)
        =ᶠ[nhdsWithin (0 : ℝ) (Set.Ici 0)] S := by
    have hnear :
        ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ici 0),
          y ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with y hy0 hy1 using ⟨hy0, hy1⟩
    filter_upwards [hnear] with y hy
    simp only [intervalDomainLift, hy, dif_pos]
    rw [resolverR_apply_eq, hS]
  have hEq1 :
      intervalDomainLift (intervalNeumannResolverR p u)
        =ᶠ[nhdsWithin (1 : ℝ) (Set.Iic 1)] S := by
    have hnear :
        ∀ᶠ y in nhdsWithin (1 : ℝ) (Set.Iic 1),
          y ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
        with y hy1 hy0 using ⟨hy0, hy1⟩
    filter_upwards [hnear] with y hy
    simp only [intervalDomainLift, hy, dif_pos]
    rw [resolverR_apply_eq, hS]
  rcases hx with h0 | h1
  · unfold intervalDomainNormalDeriv
    rw [if_pos h0]
    have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have hEqAt0 : intervalDomainLift (intervalNeumannResolverR p u) 0 = S 0 := by
      simp only [intervalDomainLift, h0Icc, dif_pos]
      rw [resolverR_apply_eq, hS]
    exact (hS0.congr_of_eventuallyEq hEq0 hEqAt0).derivWithin
      (uniqueDiffWithinAt_Ici (0 : ℝ))
  · unfold intervalDomainNormalDeriv
    rw [if_neg (by rw [h1]; norm_num), if_pos h1]
    have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have hEqAt1 : intervalDomainLift (intervalNeumannResolverR p u) 1 = S 1 := by
      simp only [intervalDomainLift, h1Icc, dif_pos]
      rw [resolverR_apply_eq, hS]
    exact (hS1.congr_of_eventuallyEq hEq1 hEqAt1).derivWithin
      (uniqueDiffWithinAt_Iic (1 : ℝ))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The concrete resolver solves the elliptic PDE once `u` has closed `C²`
and homogeneous endpoint derivative data. -/
theorem coupledChemical_ellipticPDE_of_closedC2_neumann
    (p : CM2Params) {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hpos : ∀ t x, 0 < t → t < T → 0 < u t x)
    (hC2 : ∀ t, 0 < t → t < T →
      ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1))
    (hN0 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) :
    ∀ t x, 0 < t → t < T → x ∈ intervalDomain.inside →
      0 = intervalDomain.laplacian (coupledChemicalConcentration p u t) x
        - p.μ * coupledChemicalConcentration p u t x
        + p.ν * (u t x) ^ p.γ := by
  intro t x ht htT hx
  have hpos_lift : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) y := by
    intro y hy
    simp only [intervalDomainLift, hy, dif_pos]
    exact hpos t ⟨y, hy⟩ ht htT
  have hdecay : SourceCoeffQuadraticDecay p (u t) :=
    sourceCoeffQuadraticDecay_of_closedC2_neumann_slice
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hpos_lift
  have hRLap := intervalNeumannResolverRLap_elliptic_identity hdecay x
  have hlap :
      intervalDomain.laplacian (coupledChemicalConcentration p u t) x =
        intervalNeumannResolverRLap p (u t) x := by
    unfold coupledChemicalConcentration
    exact resolver_laplacian_eq_RLap_of_sourceDecay hdecay hx
  have hsource :
      intervalNeumannResolverSourceValue p (u t) x =
        p.ν * intervalDomainLift (u t) x.1 ^ p.γ :=
    sourceValue_eq_powerSource_of_closedC2_neumann
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hpos_lift x
  have hxIcc : x.1 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  rw [hlap, hRLap, hsource]
  have hxsub : (⟨x.1, hxIcc⟩ : intervalDomainPoint) = x := Subtype.ext rfl
  simp only [coupledChemicalConcentration, intervalDomainLift, hxIcc, dif_pos]
  rw [hxsub]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Boundary conditions for `u` and its concrete resolver from closed `C²`
and homogeneous endpoint derivative data for `u`. -/
theorem coupledChemical_neumannBC_of_closedC2_neumann
    (p : CM2Params) {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hpos : ∀ t x, 0 < t → t < T → 0 < u t x)
    (hC2 : ∀ t, 0 < t → t < T →
      ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1))
    (hN0 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hN1 : ∀ t, 0 < t → t < T →
      Filter.Tendsto (deriv (intervalDomainLift (u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) :
    ∀ t x, 0 < t → t < T → x ∈ intervalDomain.boundary →
      intervalDomain.normalDeriv (u t) x = 0 ∧
      intervalDomain.normalDeriv (coupledChemicalConcentration p u t) x = 0 := by
  intro t x ht htT hx
  have hpos_lift : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) y := by
    intro y hy
    simp only [intervalDomainLift, hy, dif_pos]
    exact hpos t ⟨y, hy⟩ ht htT
  have hdecay : SourceCoeffQuadraticDecay p (u t) :=
    sourceCoeffQuadraticDecay_of_closedC2_neumann_slice
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hpos_lift
  constructor
  · exact normalDeriv_zero_of_closedC2_neumann
      (hC2 t ht htT) (hN0 t ht htT) (hN1 t ht htT) hx
  · change intervalDomainNormalDeriv (coupledChemicalConcentration p u t) x = 0
    unfold coupledChemicalConcentration
    exact resolver_normalDeriv_zero_of_sourceDecay hdecay hx
end Chemotaxis.IntervalCoupledRegularityBootstrap
end
end

section
open Chemotaxis.PDE
open MeasureTheory Filter Topology
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondPointWeight)
open Chemotaxis.IntervalDuhamelClosedC2 (cosineCoeffSeries_contDiff_two cosineCoeffSeries_deriv2_eq
  cosineCoeffSeries_grad_hasDerivAt unitIntervalCosineHeatValue_spatial_second_deriv
  unitIntervalCosineHeatSecondPointWeight_eq_neg_eigenvalue_mul)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.FullKernelCosineExpansion (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The propagator's second `x`-derivative equals the spectral second value on the
OPEN interval, via an open-neighbourhood `deriv`-congruence: `S(σ)h` and the
cosine heat value agree on the open `Ioo 0 1` (`…_eq_cosineHeatValue_Icc`), hence so
do their first derivatives near each interior point, hence the second derivatives at
each interior point coincide.  The spectral side is then `unitIntervalCosineHeatSecondValue`
(`unitIntervalCosineHeatValue_spatial_second_deriv`). -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  -- The two functions agree on the open set `Ioo 0 1`.
  have hEqOn : Set.EqOn (fun w : ℝ => intervalFullSemigroupOperator σ h w)
      (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) (Set.Ioo (0:ℝ) 1) :=
    fun w hw => intervalFullSemigroupOperator_eq_cosineHeatValue_Icc hσ hh hM
      (Set.Ioo_subset_Icc_self hw)
  -- first derivatives agree near every interior point.
  have hderiv1 : Set.EqOn
      (deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w))
      (deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w))
      (Set.Ioo (0:ℝ) 1) := by
    intro y hy
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hy) hEqOn)
  -- second derivatives at `x` coincide.
  have hstep : deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = deriv (fun z : ℝ => deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) z)
          x :=
    Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx) hderiv1)
  rw [hstep, unitIntervalCosineHeatValue_spatial_second_deriv hσ hM]
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.FullKernelCosineExpansion
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst weightedHeatHessConst_nonneg
  cosineCoeffs)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondValue_continuous)
open Chemotaxis.Paper2 (intervalNeumannHeatSemigroup neumannHeat_Linf_to_Ctheta gradSmoothingConst
  gradSmoothingConst_nonneg intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The propagator's second `x`-derivative `∂ₓₓS(σ)h`, written as the spectral second
value `unitIntervalCosineHeatSecondValue σ ĥ` — a globally `C²` cosine series, hence
CONTINUOUS on all of `ℝ` (incl. the endpoints `0,1`).  On the OPEN interior the two
agree (`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo`); this spectral
form is the endpoint-robust representative used to close the `Icc` estimate. -/
theorem neumannHeatSecondValue_continuous {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ}
    {M : ℝ} (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    Continuous (fun x : ℝ => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x) :=
  unitIntervalCosineHeatSecondValue_continuous hσ hM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The full Neumann semigroup only sees source values on `[0,1]`. -/
theorem intervalFullSemigroupOperator_congr_on_Icc {t : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y = g y) (x : ℝ) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  refine MeasureTheory.integral_congr_ae ?_
  rw [Chemotaxis.IntervalDomain.intervalMeasure]
  refine (MeasureTheory.ae_restrict_iff' (by
    simp [Chemotaxis.IntervalDomain.intervalSet])).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Chemotaxis.IntervalDomain.intervalSet] using hy
  simp [hfg y hyIcc]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The literal second derivative of the propagator equals the spectral second value
on the closed interval. -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv
        (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  set S : ℝ → ℝ := fun w => intervalFullSemigroupOperator σ h w with hS
  set F : ℝ → ℝ := fun w => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) w with hF
  have hS2 : ContDiff ℝ 2 S := by
    rw [hS]
    exact intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
      hσ hh hM
  have hSderiv : ContDiff ℝ 1 (deriv S) := by
    simpa using (hS2.deriv' : ContDiff ℝ 1 (deriv S))
  have hLcont : Continuous (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) :=
    hSderiv.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hFcont : Continuous F := by
    rw [hF]
    exact neumannHeatSecondValue_continuous hσ hM
  have hEqOn : Set.EqOn
      (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) F
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    rw [hS, hF]
    exact intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo hσ hh hM hy
  have hclos := hEqOn.closure hLcont hFcont
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclos
  simpa [hS, hF] using hclos hx
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- At positive time, the target-time derivative of the full Neumann semigroup
is its literal second spatial derivative at every point of the closed interval.

This is the public endpoint-safe wrapper around
`unitIntervalCosineHeatValue_hasDerivAt_time` and
`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc`. -/
theorem intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
    {t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ n, |cosineCoeffs f n| ≤ M)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ => intervalFullSemigroupOperator r f x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator t f z) y) x)
      t := by
  have htime :
      HasDerivAt
        (fun r : ℝ => unitIntervalCosineHeatValue r (cosineCoeffs f) x)
        (unitIntervalCosineHeatSecondValue t (cosineCoeffs f) x) t :=
    Chemotaxis.IntervalDuhamelClosedC2.unitIntervalCosineHeatValue_hasDerivAt_time
      ht hM
  have htime_semigroup :
      HasDerivAt
        (fun r : ℝ => intervalFullSemigroupOperator r f x)
        (unitIntervalCosineHeatSecondValue t (cosineCoeffs f) x) t := by
    refine htime.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact
      Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
        hr hf hM hx
  rw [intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc ht hf hM hx]
  exact htime_semigroup
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Faithful subtype-datum form of the positive-time generator identity.

Continuity of `u₀` is the only datum hypothesis.  Compactness supplies a
coefficient bound internally.  The continuous clipped extension and the
zero-extension lift agree on `[0,1]`, which is all the full Neumann operator
sees. -/
theorem intervalFullSemigroupOperator_lift_hasDerivAt_time_secondDeriv_Icc
    {u₀ : intervalDomainPoint → ℝ} (hu₀ : Continuous u₀)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ =>
        intervalFullSemigroupOperator r (intervalDomainLift u₀) x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ =>
          intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x)
      t := by
  let f : ℝ → ℝ := fun y => u₀ (unitClip y)
  have hf : Continuous f := hu₀.comp unitClip_continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ := max B 0
  have hC : 0 ≤ C := by
    exact le_max_right B 0
  have hf_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ C := by
    intro y hy
    have hyB := hB y hy
    rw [Real.norm_eq_abs] at hyB
    exact hyB.trans (le_max_left B 0)
  have hcoeff : ∀ n, |cosineCoeffs f n| ≤ 2 * C :=
    cosineCoeffs_abs_le_of_continuous_bounded hf.continuousOn hC hf_bound
  have hmain :=
    intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
      ht hf hcoeff hx
  have hlift_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift u₀ y = f y := by
    intro y hy
    simp [f, intervalDomainLift, hy, unitClip_of_mem hy]
  have hsemigroup : ∀ r z,
      intervalFullSemigroupOperator r (intervalDomainLift u₀) z =
        intervalFullSemigroupOperator r f z := by
    intro r z
    exact intervalFullSemigroupOperator_congr_on_Icc hlift_eq z
  have htime_eq :
      (fun r : ℝ =>
        intervalFullSemigroupOperator r (intervalDomainLift u₀) x) =
      (fun r : ℝ => intervalFullSemigroupOperator r f x) := by
    funext r
    exact hsemigroup r x
  have hspace_eq :
      (fun z : ℝ =>
        intervalFullSemigroupOperator t (intervalDomainLift u₀) z) =
      (fun z : ℝ => intervalFullSemigroupOperator t f z) := by
    funext z
    exact hsemigroup t z
  rw [htime_eq, hspace_eq]
  exact hmain
end Chemotaxis.Paper2
end
end

section
open MeasureTheory
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalCoupledRegularityBootstrap
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.IntervalFullKernelInterchange
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalSemigroupNeumann
open Chemotaxis.Paper2
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainClassicalRegularity_of_atoms
    {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (A : IntervalClassicalRegularityAtoms T u v) :
    intervalDomainClassicalRegularity T u v := by
  exact ⟨A.interiorC2, A.timeC1, A.jointTimeDeriv, A.neumannLimits,
    A.closedC2, A.closedJointTimeDeriv, A.jointValue⟩
end Chemotaxis.IntervalCoupledRegularityBootstrap
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The splice of two faithful general-`m` classical solutions agreeing on
the overlap is classical on every horizon covered by the restarted branch. -/
theorem piecewiseClassicalWorksM
    (p : CM2Params)
    {T₁ T₂ τ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hτ : 0 < τ) (hτT₁ : τ < T₁)
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (hovU : ∀ s, τ < s → s < T₁ → ∀ x, u₁ s x = u₂ (s - τ) x)
    (hovV : ∀ s, τ < s → s < T₁ → ∀ x, v₁ s x = v₂ (s - τ) x)
    {T' : ℝ} (hT' : 0 < T') (hT'le : T' ≤ τ + T₂) :
    IsPaper2ClassicalSolution intervalDomainM p T'
      (fun t x => if t < T₁ then u₁ t x else u₂ (t - τ) x)
      (fun t x => if t < T₁ then v₁ t x else v₂ (t - τ) x) := by
  exact splice_isClassical p hT₁ hT₂ hτ hτT₁ hsol₁ hsol₂ hovU hovV
    (fun _ _ => rfl) (fun _ _ => rfl) hT' hT'le
end Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical
end
end

section
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateDuhamel_intervalIntegrable_of_measurable_bound)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- At every positive lag, the target-time derivative of the conjugate
operator is its literal second spatial derivative, including at the two
Neumann endpoints. -/
theorem intervalConjugateKernelOperator_hasDerivAt_time_secondDeriv_Icc
    {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun q : ℝ => intervalConjugateKernelOperator q Q x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalConjugateKernelOperator r Q z) y) x)
      r := by
  have hr2 : 0 < r / 2 := by positivity
  let B : ℝ → ℝ := fun z => intervalConjugateKernelOperator (r / 2) Q z
  have hBdiff : Differentiable ℝ B := fun z =>
    (Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_hasDerivAt
      hr2 hQint hQbound z).differentiableAt
  have hBcont : Continuous B := hBdiff.continuous
  obtain ⟨M, hM⟩ :=
    intervalConjugateKernelOperator_cosineCoeff_bounded hr2 hQcont
  have hheat := intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
    (t := r / 2) (x := x) hr2 hBcont hM hx
  have hheat' :
      HasDerivAt
        (fun q : ℝ => intervalFullSemigroupOperator q B x)
        (deriv (fun y : ℝ => deriv
          (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) y) x)
        (r - r / 2) := by
    simpa only [show r - r / 2 = r / 2 by ring] using hheat
  have hshift : HasDerivAt (fun q : ℝ => q - r / 2) 1 r :=
    (hasDerivAt_id r).sub_const (r / 2)
  have hfactored :
      HasDerivAt
        (fun q : ℝ => intervalFullSemigroupOperator (q - r / 2) B x)
        (deriv (fun y : ℝ => deriv
          (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) y) x)
        r := by
    have hsimpa := hheat'.comp r hshift
    simp only [mul_one] at hsimpa ⊢; exact hsimpa
  have htimeEq :
      (fun q : ℝ => intervalFullSemigroupOperator (q - r / 2) B x) =ᶠ[nhds r]
        (fun q : ℝ => intervalConjugateKernelOperator q Q x) := by
    filter_upwards [Ioi_mem_nhds (by linarith : r / 2 < r)] with q hq
    have hlag : 0 < q - r / 2 := sub_pos.mpr hq
    simpa [B, show q - r / 2 + r / 2 = q by ring] using
      intervalFullSemigroupOperator_comp_conjugateKernel
        hlag hr2 hQcont hQint hQbound hx
  have hspaceEq :
      (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) =ᶠ[nhds x]
        (fun z : ℝ => intervalConjugateKernelOperator r Q z) := by
    simpa [B] using
      intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc
        hr hQcont hQint hQbound hx
  have hsecondEq :
      deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (r / 2) B z) y) x =
        deriv (fun y : ℝ => deriv
          (fun z : ℝ => intervalConjugateKernelOperator r Q z) y) x :=
    hspaceEq.deriv.deriv_eq
  rw [← hsecondEq]
  exact hfactored.congr_of_eventuallyEq htimeEq.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A positive lower lag gives one constant dominating the actual target-time
derivative of every later conjugate slice. -/
theorem intervalConjugateKernelOperator_timeDeriv_abs_le_of_lower
    {d r : ℝ} (hd : 0 < d) (hdr : d ≤ r)
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (fun q : ℝ => intervalConjugateKernelOperator q Q x) r| ≤
      (5 * Real.sqrt 2 / 2) * (d / 2) ^ (-(1 : ℝ)) *
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (d / 2) ^ (-(1 / 2) : ℝ) * CQ) := by
  have hr : 0 < r := hd.trans_le hdr
  have hd2 : 0 < d / 2 := by positivity
  have hhalf : d / 2 ≤ r / 2 := by linarith
  have hp1 : (r / 2) ^ (-(1 : ℝ)) ≤ (d / 2) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hd2 hhalf (by norm_num)
  have hp2 : (r / 2) ^ (-(1 / 2) : ℝ) ≤ (d / 2) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hd2 hhalf (by norm_num)
  have hCQ : 0 ≤ CQ := (abs_nonneg (Q 0)).trans (hQbound 0)
  rw [(intervalConjugateKernelOperator_hasDerivAt_time_secondDeriv_Icc
    hr hQcont hQint hQbound hx).deriv]
  refine (intervalConjugateKernelOperator_secondDeriv_abs_le_of_split_Icc
    hr hQcont hQint hQbound hx).trans ?_
  have hCmix : 0 ≤ 5 * Real.sqrt 2 / 2 := by positivity
  have hCg : 0 ≤
      Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left hp1 hCmix)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp2 hCg) hCQ)
    (mul_nonneg (mul_nonneg hCg (Real.rpow_nonneg (by positivity) _)) hCQ)
    (mul_nonneg hCmix (Real.rpow_nonneg (by positivity) _))
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff intervalNeumannResolverCoeff
  intervalNeumannResolverWeight)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded cosineCoeffs_hasDerivAt_of_smooth_param)
open Chemotaxis.IntervalDomainPositiveWindowK1OnEndpoint (cosineCoeffs_continuousOn_of_jointContinuousOn_Icc)
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The source coefficients stored by the concrete resolver are exactly the
cosine coefficients of `ν u^γ`. -/
theorem resolverSourceCoeff_re_eq_resolverPowerSourceCoeff
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ) :
    (intervalNeumannResolverSourceCoeff p (u t) k).re =
      resolverPowerSourceCoeff p u t k := by
  simp [resolverPowerSourceCoeff, resolverPowerSource,
    intervalNeumannResolverSourceCoeff, cosineCoeffs]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Closed-space series identity for the actual elliptic resolver. -/
theorem coupledChemicalConcentration_lift_eq_resolverPowerSeries
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalDomainLift (coupledChemicalConcentration p u t) x =
      ∑' k : ℕ, resolverPowerSourceCoeff p u t k *
        intervalNeumannResolverWeight p k * cosineMode k x := by
  let X : intervalDomainPoint := ⟨x, hx⟩
  have hR := Chemotaxis.IntervalResolverSpatialC2.resolverR_eq_cosineSeries
    (p := p) (u := u t) X
  simp only [coupledChemicalConcentration, intervalDomainLift, hx, dif_pos]
  rw [hR]
  apply tsum_congr
  intro k
  rw [Chemotaxis.IntervalResolverGradientTransfer.resolverCoeff_re_eq]
  rw [resolverSourceCoeff_re_eq_resolverPowerSourceCoeff]
  simp [intervalNeumannResolverWeight, div_eq_mul_inv, X, mul_assoc]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the power source on the positive-time closed slab. -/
theorem ResolverTimeFromJointUTData.powerSource_jointContinuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn (Function.uncurry (resolverPowerSource p u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hpow : ContinuousOn
      (fun q : ℝ × ℝ => intervalDomainLift (u q.1) q.2 ^ p.γ)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    H.jointValue.rpow_const (fun q hq => by
      obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
      exact Or.inl (ne_of_gt (H.positive q.1 ht q.2 hx)))
  exact continuousOn_const.mul hpow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the physical source derivative on the same slab. -/
theorem ResolverTimeFromJointUTData.powerSourceTimeDeriv_jointContinuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry (resolverPowerSourceTimeDeriv p u ut))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hpow : ContinuousOn
      (fun q : ℝ × ℝ => intervalDomainLift (u q.1) q.2 ^ (p.γ - 1))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    H.jointValue.rpow_const (fun q hq => by
      obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
      exact Or.inl (ne_of_gt (H.positive q.1 ht q.2 hx)))
  have hc : ContinuousOn (fun _ : ℝ × ℝ => p.ν * p.γ)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_const
  exact ((hc.mul hpow).mul H.jointTimeDeriv).congr (by
    intro q _hq
    rfl)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise chain rule for the power source, including the two spatial
endpoints. -/
theorem ResolverTimeFromJointUTData.powerSource_hasDerivAt
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => resolverPowerSource p u s x)
      (resolverPowerSourceTimeDeriv p u ut t x) t := by
  have hpow := (H.hasTimeDeriv t ht x hx).rpow_const (p := p.γ)
    (Or.inl (ne_of_gt (H.positive t ht x hx)))
  have hmul := hpow.const_mul p.ν
  refine hmul.congr_deriv ?_
  simp [resolverPowerSourceTimeDeriv]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A jointly continuous family on a compact time-space box has cosine
coefficients bounded uniformly in both time and mode. -/
 theorem exists_uniform_cosineCoeff_bound_on_timeIcc
    {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ C, ∀ t ∈ Set.Icc a b, ∀ k : ℕ, |cosineCoeffs (f t) k| ≤ C := by
  classical
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hfK : ContinuousOn (Function.uncurry f) K := hf
  obtain ⟨B, hB⟩ := hKcompact.bddAbove_image hfK.norm
  let B' : ℝ := max B 0
  have hB'nn : 0 ≤ B' := le_max_right B 0
  have hfb : ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |f t x| ≤ B' := by
    intro t ht x hx
    have hmem : (t, x) ∈ K := Set.mem_prod.mpr ⟨ht, hx⟩
    have hraw : ‖Function.uncurry f (t, x)‖ ≤ B :=
      hB (Set.mem_image_of_mem _ hmem)
    simpa [K, B', Function.uncurry, Real.norm_eq_abs] using
      hraw.trans (le_max_left B 0)
  refine ⟨2 * B', ?_⟩
  intro t ht k
  have hsec : ContinuousOn (f t) (Set.Icc (0 : ℝ) 1) := by
    exact hfK.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => Set.mem_prod.mpr ⟨ht, hx⟩)
  exact cosineCoeffs_abs_le_of_continuous_bounded hsec hB'nn
    (fun x hx => hfb t ht x hx) k
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Local time differentiation of every power-source cosine coefficient. -/
theorem ResolverTimeFromJointUTData.powerSourceCoeff_hasDerivAt
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (k : ℕ) :
    HasDerivAt (fun s : ℝ => resolverPowerSourceCoeff p u s k)
      (resolverPowerSourceTimeDerivCoeff p u ut t k) t := by
  let δ : ℝ := min t (T - t) / 2
  have ht0 : 0 < t := ht.1
  have htT : 0 < T - t := sub_pos.mpr ht.2
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδt : δ ≤ t / 2 := by
    dsimp [δ]
    gcongr
    exact min_le_left _ _
  have hδT : δ ≤ (T - t) / 2 := by
    dsimp [δ]
    gcongr
    exact min_le_right _ _
  have hball : Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith
  have hslab : Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
    intro s hs
    have hlo : 0 < t - δ := by linarith [hδt, ht0]
    have hhi : t + δ < T := by linarith [hδT, ht.2]
    exact ⟨hlo.trans_le hs.1, hs.2.trans_lt hhi⟩
  have hf_int : ∀ᶠ s in 𝓝 t,
      IntervalIntegrable (resolverPowerSource p u s) volume (0 : ℝ) 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hsec : ContinuousOn (resolverPowerSource p u s)
        (Set.Icc (0 : ℝ) 1) := by
      exact H.powerSource_jointContinuousOn.comp
        (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => Set.mem_prod.mpr ⟨hs, hx⟩)
    exact (hsec.mono (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).intervalIntegrable
  have hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun r : ℝ => resolverPowerSource p u r x)
        (resolverPowerSourceTimeDeriv p u ut s x) s := by
    intro x hx s hs
    exact H.powerSource_hasDerivAt (hball hs) (Set.Ioo_subset_Icc_self hx)
  have hcont : ContinuousOn
      (Function.uncurry (resolverPowerSourceTimeDeriv p u ut))
      (Set.Icc (t - δ) (t + δ) ×ˢ Set.Icc (0 : ℝ) 1) :=
    H.powerSourceTimeDeriv_jointContinuousOn.mono (fun q hq =>
      Set.mem_prod.mpr ⟨hslab (Set.mem_prod.mp hq).1, (Set.mem_prod.mp hq).2⟩)
  exact cosineCoeffs_hasDerivAt_of_smooth_param
    (f := resolverPowerSource p u)
    (f' := resolverPowerSourceTimeDeriv p u ut)
    (τ := t) (δ := δ) (n := k) hδ hf_int hdiff hcont
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Each derivative coefficient is continuous on the whole positive-time
interval.  The proof is local on compact positive windows. -/
theorem ResolverTimeFromJointUTData.powerSourceTimeDerivCoeff_continuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (k : ℕ) :
    ContinuousOn (fun t : ℝ => resolverPowerSourceTimeDerivCoeff p u ut t k)
      (Set.Ioo (0 : ℝ) T) := by
  rw [isOpen_Ioo.continuousOn_iff]
  intro t ht
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hsub : Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact ⟨⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hbT⟩, hx⟩
  have hclosed := cosineCoeffs_continuousOn_of_jointContinuousOn_Icc
    (f := resolverPowerSourceTimeDeriv p u ut) (c := a) (T := b) k
    (H.powerSourceTimeDeriv_jointContinuousOn.mono hsub)
  have hnhds : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds hat htb
  exact hclosed.continuousAt hnhds
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform coefficient bounds on any compact positive time window. -/
theorem ResolverTimeFromJointUTData.exists_powerSourceCoeff_bounds_on_Icc
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {a b : ℝ} (ha : 0 < a) (hb : b < T) :
    ∃ A D,
      (∀ t ∈ Set.Icc a b, ∀ k : ℕ,
        |resolverPowerSourceCoeff p u t k| ≤ A) ∧
      (∀ t ∈ Set.Icc a b, ∀ k : ℕ,
        |resolverPowerSourceTimeDerivCoeff p u ut t k| ≤ D) := by
  have hsub : Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩, hx⟩
  obtain ⟨A, hA⟩ := exists_uniform_cosineCoeff_bound_on_timeIcc
    (f := resolverPowerSource p u)
    (H.powerSource_jointContinuousOn.mono hsub)
  obtain ⟨D, hD⟩ := exists_uniform_cosineCoeff_bound_on_timeIcc
    (f := resolverPowerSourceTimeDeriv p u ut)
    (H.powerSourceTimeDeriv_jointContinuousOn.mono hsub)
  exact ⟨A, D, hA, hD⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The actual lifted elliptic resolver has the derivative represented by the
weighted cosine series of `ν γ u^(γ-1) ut`, at every closed-space point. -/
theorem ResolverTimeFromJointUTData.coupledChemical_lift_hasDerivAt
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) x)
      (resolverTimeDerivFromJointUT p u ut t x) t := by
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  let I : Set ℝ := Set.Ioo a b
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have htI : t ∈ I := ⟨hat, htb⟩
  obtain ⟨A, D, hA, hD⟩ :=
    H.exists_powerSourceCoeff_bounds_on_Icc (p := p) ha hbT
  have hcoeff : ∀ k s, s ∈ I →
      HasDerivAt (fun r : ℝ => resolverPowerSourceCoeff p u r k)
        (resolverPowerSourceTimeDerivCoeff p u ut s k) s := by
    intro k s hs
    have hsGlobal : s ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_of_lt_of_le ha hs.1.le, lt_of_le_of_lt hs.2.le hbT⟩
    exact H.powerSourceCoeff_hasDerivAt hsGlobal k
  have hseries : HasDerivAt
      (fun s : ℝ => ∑' k : ℕ, resolverPowerSourceCoeff p u s k *
        intervalNeumannResolverWeight p k * cosineMode k x)
      (resolverTimeDerivFromJointUT p u ut t x) t := by
    simpa [resolverTimeDerivFromJointUT] using
      (resolverWeightedCosineSeries_hasDerivAt_of_local_uniform
        p (I := I) (a := resolverPowerSourceCoeff p u)
        (adot := resolverPowerSourceTimeDerivCoeff p u ut)
        (A := A) (D := D)
        (by simpa [I] using isOpen_Ioo)
        (by simpa [I] using isPreconnected_Ioo)
        hcoeff
        (fun s hs k => hA s ⟨hs.1.le, hs.2.le⟩ k)
        (fun s hs k => hD s ⟨hs.1.le, hs.2.le⟩ k)
        htI x)
  have hfun :
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) x) =
      (fun s : ℝ => ∑' k : ℕ, resolverPowerSourceCoeff p u s k *
        intervalNeumannResolverWeight p k * cosineMode k x) := by
    funext s
    exact coupledChemicalConcentration_lift_eq_resolverPowerSeries p u s hx
  rw [hfun]
  exact hseries
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On each compact positive time window, the resolver time-derivative
representative is jointly continuous up to the spatial endpoints. -/
theorem ResolverTimeFromJointUTData.resolverTimeDeriv_continuousOn_timeIcc
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {a b : ℝ} (ha : 0 < a) (hb : b < T) :
    ContinuousOn (Function.uncurry (resolverTimeDerivFromJointUT p u ut))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
  obtain ⟨A, D, hA, hD⟩ :=
    H.exists_powerSourceCoeff_bounds_on_Icc (p := p) ha hb
  have htimeSub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) T := by
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have hcont : ∀ k, ContinuousOn
      (fun t : ℝ => resolverPowerSourceTimeDerivCoeff p u ut t k)
      (Set.Icc a b) := fun k =>
    (H.powerSourceTimeDerivCoeff_continuousOn (p := p) k).mono htimeSub
  exact (resolverWeightedCosineSeries_continuousOn_prod_Icc
            p (I := Set.Icc a b)
            (a := resolverPowerSourceTimeDerivCoeff p u ut) (A := D)
            hcont hD)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global positive-time joint continuity of the explicit resolver derivative.
Only local compact bounds are used; no bound near time zero or the horizon is
assumed. -/
theorem ResolverTimeFromJointUTData.resolverTimeDeriv_jointContinuousOn
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn (Function.uncurry (resolverTimeDerivFromJointUT p u ut))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1
  change ContinuousOn (Function.uncurry (resolverTimeDerivFromJointUT p u ut)) S
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  let N : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.univ
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hlocal := H.resolverTimeDeriv_continuousOn_timeIcc
    (p := p) ha hbT
  have hqLocal : (t, x) ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨hat.le, htb.le⟩, hx⟩
  have hNnhds : N ∈ 𝓝 (t, x) := by
    exact (isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨hat, htb⟩, Set.mem_univ x⟩
  have hmem : S ∩ N ∈ nhdsWithin (t, x) S :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hNnhds)
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  have hsub : S ∩ N ⊆ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨s, y⟩ ⟨⟨hs, hy⟩, ⟨hsN, _⟩⟩
    exact ⟨⟨hsN.1.le, hsN.2.le⟩, hy⟩
  exact (hlocal (t, x) hqLocal).mono hsub
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Derivative-value form of the closed-space resolver differentiation
theorem. -/
theorem ResolverTimeFromJointUTData.coupledChemical_lift_timeDeriv_eq
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv
        (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) x) t =
      resolverTimeDerivFromJointUT p u ut t x :=
  (H.coupledChemical_lift_hasDerivAt (p := p) ht hx).deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the literal `deriv` field of the actual elliptic
resolver on `Ioo 0 T × Icc 0 1`. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeDeriv_jointContinuousOn_closed
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine H.resolverTimeDeriv_jointContinuousOn (p := p) |>.congr ?_
  intro q hq
  obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
  simpa [Function.uncurry] using
    (H.coupledChemical_lift_timeDeriv_eq (p := p) ht hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Open-space restriction of the preceding closed-slab theorem. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeDeriv_jointContinuousOn_interior
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) :=
  (H.coupledChemical_timeDeriv_jointContinuousOn_closed (p := p)).mono
    (Set.prod_mono_right Set.Ioo_subset_Icc_self)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Genuine time derivative of the subtype-valued resolver slice at every
closed-space point. -/
theorem ResolverTimeFromJointUTData.coupledChemical_hasDerivAt_time
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => coupledChemicalConcentration p u s X)
      (resolverTimeDerivFromJointUT p u ut t X.1) t := by
  have h := H.coupledChemical_lift_hasDerivAt (p := p) ht X.2
  have hfun :
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) X.1) =
      (fun s : ℝ => coupledChemicalConcentration p u s X) := by
    funext s
    simp [intervalDomainLift]
  rw [hfun] at h
  exact h
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Time differentiability of the actual resolver at every closed-space
point. -/
theorem ResolverTimeFromJointUTData.coupledChemical_differentiableAt_time
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    DifferentiableAt ℝ (fun s : ℝ => coupledChemicalConcentration p u s X) t :=
  (H.coupledChemical_hasDerivAt_time (p := p) X ht).differentiableAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- For every fixed closed-space point, the actual resolver time derivative is
continuous on the full positive-time interval. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeDeriv_continuousOn_fixed_x
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) :
    ContinuousOn
      (fun t : ℝ => deriv
        (fun s : ℝ => coupledChemicalConcentration p u s X) t)
      (Set.Ioo (0 : ℝ) T) := by
  have hline : ContinuousOn
      (fun t : ℝ => deriv
        (fun s : ℝ =>
          intervalDomainLift (coupledChemicalConcentration p u s) X.1) t)
      (Set.Ioo (0 : ℝ) T) := by
    exact (H.coupledChemical_timeDeriv_jointContinuousOn_closed (p := p)).comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => Set.mem_prod.mpr ⟨ht, X.2⟩)
  have hfun :
      (fun s : ℝ => intervalDomainLift (coupledChemicalConcentration p u s) X.1) =
      (fun s : ℝ => coupledChemicalConcentration p u s X) := by
    funext s
    simp [intervalDomainLift]
  rw [hfun] at hline
  exact hline
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The complete `v`-side time-slice field consumed by classical regularity. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeSlices
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) :
    (∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun s : ℝ => coupledChemicalConcentration p u s X) t) ∧
    ContinuousOn
      (fun t : ℝ => deriv
        (fun s : ℝ => coupledChemicalConcentration p u s X) t)
      (Set.Ioo (0 : ℝ) T) :=
  ⟨fun _ ht => H.coupledChemical_differentiableAt_time (p := p) X ht,
    H.coupledChemical_timeDeriv_continuousOn_fixed_x (p := p) X⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- One-shot package of exactly the three `v`-side time-regularity outputs:
time slices at every closed-space point, open-slab joint continuity, and
closed-slab joint continuity. -/
theorem ResolverTimeFromJointUTData.coupledChemical_timeRegularity
    {p : CM2Params} {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    (∀ X : intervalDomainPoint,
      (∀ t ∈ Set.Ioo (0 : ℝ) T,
        DifferentiableAt ℝ
          (fun s : ℝ => coupledChemicalConcentration p u s X) t) ∧
      ContinuousOn
        (fun t : ℝ => deriv
          (fun s : ℝ => coupledChemicalConcentration p u s X) t)
        (Set.Ioo (0 : ℝ) T)) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) ∧
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv
            (fun s : ℝ =>
              intervalDomainLift (coupledChemicalConcentration p u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
  ⟨fun X => H.coupledChemical_timeSlices (p := p) X,
    H.coupledChemical_timeDeriv_jointContinuousOn_interior (p := p),
    H.coupledChemical_timeDeriv_jointContinuousOn_closed (p := p)⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.PDE.PositiveFloorPicard
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalFullSemigroupOperator_Linfty_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM IntervalConjugateMildSolutionM
  chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_integrable_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.IntervalMildPicardThreshold (intervalFullSemigroupOperator_joint_measurable_prime
  intervalDomainLift_measurable_of_continuous_prime logisticLifted_joint_measurable_prime)
open Chemotaxis.IntervalDuhamelIntegrability (intervalFullSemigroupOperator_continuous_of_bounded)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every paper-positive datum for the faithful domain has a genuine
general-`m` mild solution. -/
theorem conjugateMildSolutionDataM_exists_paperPositive
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀) :
    Nonempty (ConjugateMildSolutionDataM p u₀) := by
  obtain ⟨Braw, hBraw⟩ := hu₀.admissible.1
  let floor : ℝ := hu₀.floor.choose
  have hfloor_pos : 0 < floor := hu₀.floor.choose_spec.1
  have hfloor_le : ∀ x, floor ≤ u₀ x := hu₀.floor.choose_spec.2
  obtain ⟨T, _hT, hfactory⟩ :=
    positiveFloorPicardDataM_exists_uniform p Braw floor hfloor_pos
  obtain ⟨D, _hDT⟩ := hfactory u₀ hu₀.admissible.2
    (fun x ↦ hBraw (Set.mem_range_self x)) hfloor_le
  exact ⟨conjugateMildSolutionDataM_of_picardData hu₀.admissible.2 D⟩
end Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_abs_le_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Initial trace of the faithful general-m mild fixed point. -/
theorem conjugateMildSolutionDataM_initialTrace
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (hu₀_cont : Continuous u₀)
    (D : ConjugateMildSolutionDataM p u₀) :
    InitialTrace intervalDomainM u₀ D.u := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    intervalConjugateDuhamelMapM_initialApproach p hu₀_cont D
      (ε / 2) (by linarith)
  refine ⟨min δ₀ D.T, lt_min hδ₀ D.hT, ?_⟩
  intro t ht htδ
  have htδ₀ : t < δ₀ := lt_of_lt_of_le htδ (min_le_left _ _)
  have htT : t ≤ D.T := (le_of_lt htδ).trans (min_le_right _ _)
  change Chemotaxis.IntervalDomain.intervalDomainSupNorm
    (fun x ↦ D.u t x - u₀ x) < ε
  unfold Chemotaxis.IntervalDomain.intervalDomainSupNorm
  have hpt : ∀ x : intervalDomainPoint, |D.u t x - u₀ x| < ε / 2 := by
    intro x
    rw [D.hmild t ht htT x]
    exact hsmall t ht htδ₀ x
  have : Nonempty intervalDomainPoint :=
    ⟨⟨0, by constructor <;> norm_num⟩⟩
  have hle : sSup (Set.range (fun x : intervalDomainPoint ↦ |D.u t x - u₀ x|)) ≤
      ε / 2 := by
    apply csSup_le (Set.range_nonempty _)
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact (hpt x).le
  linarith
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The lifted faithful mild solution is jointly continuous on the whole
strict-positive-time physical slab, including both spatial endpoints. -/
theorem conjugateMildM_jointValue_u
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) ↦ intervalDomainLift (D.u t) x))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  apply jointContinuousOn_Ioo_of_timeSlices_and_positiveStripHolder
    (theta := (1 : ℝ) / 2) (by norm_num)
  · intro x hx
    have htime := conjugateMildM_timeSlice_continuousOn_Ioc
      D hu0_bound hu0_meas ⟨x, hx⟩
    have htime_open := htime.mono (by
      intro t (ht : t ∈ Set.Ioo (0 : ℝ) D.T)
      exact ⟨ht.1, ht.2.le⟩)
    simpa [intervalDomainLift, hx] using htime_open
  · intro tau htau
    obtain ⟨K, hK, hholder⟩ := conjugateMildM_positiveTime_holder
      D hu0_bound hu0_meas
        (θ := (1 : ℝ) / 2) (τ := tau)
        (by norm_num) (by norm_num) htau
    refine ⟨K, hK, ?_⟩
    intro t ht x hx y hy
    simpa [intervalDomainLift, hx, hy] using
      hholder t ht ⟨x, hx⟩ ⟨y, hy⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Initial trace supplies a uniform pointwise cap on a short interval. -/
theorem exists_initial_trace_pointwise_upper
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ∃ δ > 0, ∃ E ≥ 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint, u t x ≤ E := by
  obtain ⟨δ, hδ, htraceδ⟩ := htrace 1 (by norm_num)
  let δ₀ : ℝ := min δ (T / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (half_pos hsol.1)
  have hu0bdd : BddAbove (range (fun x : intervalDomainPoint => |u₀ x|)) := by
    simpa [intervalDomainM] using hu₀.admissible.1
  obtain ⟨M₀, hM₀⟩ := hu0bdd
  have hM₀nonneg : 0 ≤ M₀ := by
    let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact (abs_nonneg (u₀ x₀)).trans (hM₀ ⟨x₀, rfl⟩)
  let E : ℝ := M₀ + 1
  have hE : 0 ≤ E := by dsimp [E]; linarith
  refine ⟨δ₀, hδ₀, E, hE, ?_⟩
  intro t ht0 htδ₀ x
  have htδ : t < δ := htδ₀.trans_le (min_le_left _ _)
  have htT : t < T :=
    lt_of_lt_of_le htδ₀ (by dsimp [δ₀]; linarith [min_le_right δ (T / 2), hsol.1])
  have hdiffBdd := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ⟨ht0, htT⟩)
    (by (exact hu₀.admissible.1))
  have hsup : intervalDomain.supNorm (fun y => u t y - u₀ y) < 1 := by
    simpa [intervalDomainM, intervalDomain] using htraceδ t ht0 htδ
  have hdiff : |u t x - u₀ x| ≤
      intervalDomain.supNorm (fun y => u t y - u₀ y) := by
    change |u t x - u₀ x| ≤ intervalDomainSupNorm (fun y => u t y - u₀ y)
    unfold intervalDomainSupNorm
    exact le_csSup hdiffBdd ⟨x, rfl⟩
  have hu₀x : |u₀ x| ≤ M₀ := hM₀ ⟨x, rfl⟩
  have htri : u t x ≤ |u t x - u₀ x| + |u₀ x| := by
    calc
      u t x = (u t x - u₀ x) + u₀ x := by ring
      _ ≤ |u t x - u₀ x| + |u₀ x| :=
        add_le_add (le_abs_self _) (le_abs_self _)
  dsimp [E]
  linarith [lt_of_le_of_lt hdiff hsup]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.IntervalDomainPositiveWindowK1OnEndpoint (cosineCoeffs_continuousOn_of_jointContinuousOn_Icc)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.PDE (intervalNeumannResolverSourceCoeff intervalNeumannResolverWeight)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The canonical elliptic power source attached to the faithful mild solution
is jointly continuous on the strict-positive-time closed spatial slab. -/
theorem conjugateMildM_resolverPowerSource_jointContinuousOn
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) ↦
          p.ν * intervalDomainLift (D.u t) x ^ p.γ))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hu := conjugateMildM_jointValue_u D hu0_bound hu0_meas
  exact continuousOn_const.mul
    (hu.rpow_const (fun _ _ => Or.inr p.hγ.le))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every canonical resolver source coefficient is continuous throughout the
faithful solution's strict-positive-time interval. -/
theorem conjugateMildM_resolverSourceCoeff_continuousOn_Ioo
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1))
    (k : ℕ) :
    ContinuousOn
      (fun s : ℝ => (intervalNeumannResolverSourceCoeff p (D.u s) k).re)
      (Set.Ioo (0 : ℝ) D.T) := by
  have hsource := conjugateMildM_resolverPowerSource_jointContinuousOn
    D hu0_bound hu0_meas
  intro s hs
  let a : ℝ := s / 2
  let b : ℝ := (s + D.T) / 2
  have ha : 0 < a := by
    dsimp [a]
    linarith [hs.1]
  have hbT : b < D.T := by
    dsimp [b]
    linarith [hs.2]
  have has : a < s := by
    dsimp [a]
    linarith [hs.1]
  have hsb : s < b := by
    dsimp [b]
    linarith [hs.2]
  have hsab : s ∈ Set.Icc a b := ⟨has.le, hsb.le⟩
  have hsub :
      Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro q hq
    obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
    exact Set.mem_prod.mpr
      ⟨⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩, hx⟩
  have hcoeffCos : ContinuousOn
      (fun r : ℝ => cosineCoeffs
        (fun x : ℝ => p.ν * intervalDomainLift (D.u r) x ^ p.γ) k)
      (Set.Icc a b) :=
    cosineCoeffs_continuousOn_of_jointContinuousOn_Icc
      (f := fun r x => p.ν * intervalDomainLift (D.u r) x ^ p.γ)
      (c := a) (T := b) k (hsource.mono hsub)
  have hcoeff : ContinuousOn
      (fun r : ℝ => (intervalNeumannResolverSourceCoeff p (D.u r) k).re)
      (Set.Icc a b) := by
    simpa [intervalNeumannResolverSourceCoeff, cosineCoeffs,
      Complex.ofReal_re] using hcoeffCos
  have hlocal : Set.Ioo a b ∈ 𝓝 s := Ioo_mem_nhds has hsb
  have hnh : Set.Icc a b ∈ 𝓝[Set.Ioo (0 : ℝ) D.T] s := by
    have hinter : Set.Ioo (0 : ℝ) D.T ∩ Set.Ioo a b ∈
        𝓝[Set.Ioo (0 : ℝ) D.T] s :=
      inter_mem_nhdsWithin _ hlocal
    exact mem_of_superset hinter (by
      intro y hy
      exact ⟨hy.2.1.le, hy.2.2.le⟩)
  exact (hcoeff.continuousWithinAt hsab).mono_of_mem_nhdsWithin hnh
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The canonical resolver source modes have one uniform bound on the whole
strict-positive-time interval. -/
theorem conjugateMildM_resolverSourceCoeff_uniform_bound
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ∀ s ∈ Set.Ioo (0 : ℝ) D.T, ∀ k,
      |(intervalNeumannResolverSourceCoeff p (D.u s) k).re| ≤
        2 * (p.ν * D.M ^ p.γ) := by
  have hsource := conjugateMildM_resolverPowerSource_jointContinuousOn
    D hu0_bound hu0_meas
  intro s hs k
  have hsec : ContinuousOn
      (fun x : ℝ => p.ν * intervalDomainLift (D.u s) x ^ p.γ)
      (Set.Icc (0 : ℝ) 1) := by
    have hmaps : Set.MapsTo (fun x : ℝ => ((s, x) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1)
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun x hx => Set.mem_prod.mpr ⟨hs, hx⟩
    have hcomp := hsource.comp
      (continuousOn_const.prodMk continuousOn_id) hmaps
    exact hcomp
  have hBnn : 0 ≤ p.ν * D.M ^ p.γ :=
    mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _)
  have hsrcBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |p.ν * intervalDomainLift (D.u s) x ^ p.γ| ≤
        p.ν * D.M ^ p.γ := by
    intro x hx
    have hpos : 0 < intervalDomainLift (D.u s) x := by
      simp only [intervalDomainLift, dif_pos hx]
      exact D.hc.trans_le (D.hfloor s hs.1 hs.2.le ⟨x, hx⟩)
    have hubAbs : |intervalDomainLift (D.u s) x| ≤ D.M := by
      simpa [intervalDomainLift, hx] using
        D.hbound s hs.1 hs.2.le ⟨x, hx⟩
    have hub : intervalDomainLift (D.u s) x ≤ D.M := by
      simpa [abs_of_pos hpos] using hubAbs
    have hpow : intervalDomainLift (D.u s) x ^ p.γ ≤ D.M ^ p.γ :=
      Real.rpow_le_rpow hpos.le hub p.hγ.le
    rw [abs_mul, abs_of_pos p.hν,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact mul_le_mul_of_nonneg_left hpow p.hν.le
  have hcos := cosineCoeffs_abs_le_of_continuous_bounded
    hsec hBnn hsrcBound k
  simpa [intervalNeumannResolverSourceCoeff, cosineCoeffs,
    Complex.ofReal_re] using hcos
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The actual elliptically coupled chemical concentration is jointly
continuous on the strict-positive-time closed spatial slab. -/
theorem conjugateMildM_jointValue_v
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) ↦
          intervalDomainLift (coupledChemicalConcentration p D.u t) x))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hseries := resolverWeightedCosineSeries_continuousOn_prod_Icc
    p
    (a := fun s k => (intervalNeumannResolverSourceCoeff p (D.u s) k).re)
    (A := 2 * (p.ν * D.M ^ p.γ))
    (fun k => conjugateMildM_resolverSourceCoeff_continuousOn_Ioo
      D hu0_bound hu0_meas k)
    (conjugateMildM_resolverSourceCoeff_uniform_bound
      D hu0_bound hu0_meas)
  refine hseries.congr (fun q hq => ?_)
  obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
  have hphysical :=
    Chemotaxis.Paper2.RegularityFromSpectrum.mildChemicalConcentration_eq_sourceWeight_series
      p D.u q.1 ⟨q.2, hx⟩
  simpa [Function.uncurry, intervalDomainLift, hx,
    coupledChemicalConcentration,
    Chemotaxis.IntervalMildToClassical.mildChemicalConcentration] using
      hphysical
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful mild solution and its actual elliptic resolver discharge
exactly the two halves of `IntervalClassicalRegularityAtoms.jointValue`. -/
theorem conjugateMildM_coupled_jointValue
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (D.u t) x))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            intervalDomainLift (coupledChemicalConcentration p D.u t) x))
        (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) :=
  ⟨conjugateMildM_jointValue_u D hu0_bound hu0_meas,
    conjugateMildM_jointValue_v D hu0_bound hu0_meas⟩
end Chemotaxis.Paper2
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem boundedBefore_of_lp_restarted_affine
    {p : CM2Params} {T P : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hm : p.m = 1) (hP : 1 < P) (hγP : p.γ ≤ P)
    (hLp : LpPowerBoundedBefore intervalDomainM P T u) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  obtain ⟨C, hpower⟩ := hLp
  obtain ⟨δ, hδ, E, hE, hearly⟩ :=
    exists_initial_trace_pointwise_upper hu₀ hsol htrace
  let w : ℝ := min (δ / 4) (1 / 2)
  have hw : 0 < w := lt_min (div_pos hδ (by norm_num)) (by norm_num)
  have hw1 : w ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have h2wδ : 2 * w < δ := by
    have := min_le_left (δ / 4) (1 / 2)
    dsimp [w]
    linarith
  let R : ℝ :=
    (fullHeatShortConstant * w ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
        (C + 1) ^ (1 / P) +
      |p.χ₀| *
        (conjugateLpLinftyConstant P *
          ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / P)) *
          (w ^ (1 - conjugateLpLinftyTheta P) /
            (1 - conjugateLpLinftyTheta P))) +
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (w ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P)))
  refine ⟨max E R, ?_⟩
  intro t ht0 htT
  change intervalDomainSupNorm (u t) ≤ max E R
  unfold intervalDomainSupNorm
  apply csSup_le
  · let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact ⟨|u t x₀|, ⟨x₀, rfl⟩⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  change |u t x| ≤ max E R
  rw [abs_of_pos (u_pos hsol ht0 htT x)]
  by_cases htEarly : t < 2 * w
  · exact (hearly t ht0 (htEarly.trans h2wδ) x).trans (le_max_left _ _)
  · have h2wt : 2 * w ≤ t := le_of_not_gt htEarly
    let a : ℝ := t - w
    have ha : 0 < a := by dsimp [a]; linarith
    have hahT : a + w < T := by dsimp [a]; simpa using htT
    have hslice := solutionSlice_le_of_restart_affine_lp
      hsol ha hw.le hahT hm hP hγP hpower hw le_rfl hw1 x.property
    have heq : intervalDomainLift (u (a + w)) x.1 = u t x := by
      dsimp [a]
      simp [intervalDomainLift]
    have hraw : u t x ≤ R := by
      rw [← heq]
      simpa [R] using hslice
    exact hraw.trans (le_max_right _ _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem boundedGlobal_of_lp_restarted_affine
    {p : CM2Params} {P C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hm : p.m = 1) (hP : 1 < P) (hγP : p.γ ≤ P)
    (hpower : ∀ t, 0 < t →
      intervalDomainM.integral (fun z => (u t z) ^ P) ≤ C) :
    IsPaper2Bounded intervalDomainM u := by
  let w : ℝ := 1 / 2
  have hw : 0 < w := by norm_num [w]
  have hw1 : w ≤ 1 := by norm_num [w]
  let R : ℝ :=
    (fullHeatShortConstant * w ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
        (C + 1) ^ (1 / P) +
      |p.χ₀| *
        (conjugateLpLinftyConstant P *
          ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / P)) *
          (w ^ (1 - conjugateLpLinftyTheta P) /
            (1 - conjugateLpLinftyTheta P))) +
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (w ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P)))
  apply IsPaper2Bounded.of_forall_ge_supNorm_le (T := 2 * w) (M := R)
  intro t ht
  let T : ℝ := t + 1
  let a : ℝ := t - w
  have hT : 0 < T := by dsimp [T]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hahT : a + w < T := by dsimp [a, T]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomainM p T u v :=
    hglobal.classical hT
  have hpowerT : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C :=
    fun τ hτ _ => hpower τ hτ
  change intervalDomainSupNorm (u t) ≤ R
  unfold intervalDomainSupNorm
  apply csSup_le
  · let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact ⟨|u t x₀|, ⟨x₀, rfl⟩⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  change |u t x| ≤ R
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith [hw]) ht
  have htT : t < T := by dsimp [T]; linarith
  rw [abs_of_pos (u_pos hsol ht0 htT x)]
  have hslice := solutionSlice_le_of_restart_affine_lp
    hsol ha hw.le hahT hm hP hγP hpowerT hw le_rfl hw1 x.property
  have heq : intervalDomainLift (u (a + w)) x.1 = u t x := by
    dsimp [a]
    simp [intervalDomainLift]
  rw [← heq]
  simpa [R] using hslice
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem critical_bounded_global_positive_restarted_affine
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm : p.m = 1)
    (hchi : 0 < p.χ₀) (hthreshold : p.χ₀ < chiBeta p) :
    IsPaper2Bounded intervalDomainM u := by
  obtain ⟨P, hPmax, C, hpower⟩ := exists_critical_lp_above_gamma_global
    hguard hu₀ hglobal htrace hbeta hm hchi hthreshold
  exact boundedGlobal_of_lp_restarted_affine hglobal hm
    (lt_of_le_of_lt (le_max_left _ _) hPmax)
    (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hPmax)) hpower
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem critical_bounded_before_positive_restarted_affine
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm : p.m = 1)
    (hchi : 0 < p.χ₀) (hthreshold : p.χ₀ < chiBeta p) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  obtain ⟨P, hPmax, hLp⟩ := exists_critical_lp_above_gamma
    hguard hu₀ hsol htrace hbeta hm hchi hthreshold
  exact boundedBefore_of_lp_restarted_affine hu₀ hsol htrace hm
    (lt_of_le_of_lt (le_max_left _ _) hPmax)
    (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hPmax)) hLp
end Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelIntegrability (continuousOn_aestronglyMeasurable_intervalMeasure
  intervalFullSemigroupOperator_diff_Linfty_of_integrable)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The concrete initial sup-norm trace controls every point of a faithful
general-`m` classical slice. -/
theorem intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀b : BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint, |u t x - u₀ x| < ε := by
  obtain ⟨δtrace, hδtrace, hsmall⟩ := htrace.eventually_small hε
  refine ⟨min δtrace T, lt_min hδtrace hsol.T_pos, ?_⟩
  intro t ht htδ x
  have httrace : t < δtrace := htδ.trans_le (min_le_left _ _)
  have htT : t < T := htδ.trans_le (min_le_right _ _)
  have hbdd := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ⟨ht, htT⟩) hu₀b
  have hsup : intervalDomainSupNorm (fun y => u t y - u₀ y) < ε := by
    simpa [intervalDomainM] using hsmall t ht httrace
  exact (le_csSup hbdd ⟨x, rfl⟩).trans_lt hsup
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A faithful positive classical branch has a uniform positive lower bound
and a uniform absolute upper bound on every compact positive-time slab. -/
theorem intervalDomainM_u_two_sided_on_compact
    {p : CM2Params} {T s t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : 0 < s) (hst : s ≤ t) (htT : t < T) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
      ∀ τ ∈ Icc s t, ∀ x : intervalDomainPoint,
        c ≤ u τ x ∧ |u τ x| ≤ M := by
  classical
  let K : Set (ℝ × ℝ) := Icc s t ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨(s, 0), ⟨Set.left_mem_Icc.mpr hst, by constructor <;> norm_num⟩⟩
  have hsub : K ⊆ Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    exact ⟨⟨hs.trans_le hτ.1, hτ.2.trans_lt htT⟩, hy⟩
  have hfield : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (y : ℝ) => intervalDomainLift (u τ) y))
      K := (hsol.regularity.2.2.2.2.2.2.1).mono hsub
  obtain ⟨qmin, hqmin, hmin⟩ := hK.exists_isMinOn hKne hfield
  obtain ⟨qmax, hqmax, hmax⟩ := hK.exists_isMaxOn hKne hfield.abs
  set c : ℝ := intervalDomainLift (u qmin.1) qmin.2 with hcdef
  set B : ℝ := |intervalDomainLift (u qmax.1) qmax.2| with hBdef
  set M : ℝ := max c B with hMdef
  have hc : 0 < c := by
    rw [hcdef]
    exact solution_lift_pos_Icc hsol
      ⟨hs.trans_le hqmin.1.1, hqmin.1.2.trans_lt htT⟩ qmin.2 hqmin.2
  have hcM : c ≤ M := by rw [hMdef]; exact le_max_left _ _
  refine ⟨c, M, hc, hcM, ?_⟩
  intro τ hτ x
  have hz : (τ, x.1) ∈ K := ⟨hτ, x.2⟩
  have hlo : c ≤ intervalDomainLift (u τ) x.1 := by
    rw [hcdef]
    exact isMinOn_iff.mp hmin (τ, x.1) hz
  have hup : |intervalDomainLift (u τ) x.1| ≤ M := by
    have hB : |intervalDomainLift (u τ) x.1| ≤ B := by
      rw [hBdef]
      exact isMaxOn_iff.mp hmax (τ, x.1) hz
    exact hB.trans (by rw [hMdef]; exact le_max_right _ _)
  constructor
  · simpa [intervalDomainLift, x.2] using hlo
  · simpa [intervalDomainLift, x.2] using hup
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The same affine restart estimate yields a horizon-independent eventual
supremum bound once the finite-power estimate is uniform for all positive
times. -/
theorem boundedGlobal_of_lp_restarted_affine_general
    {p : CM2Params} {P Q C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hP : 1 < P) (hQ : 1 < Q) (hmQ : p.m * Q = P)
    (hγP : p.γ ≤ P)
    (hpower : ∀ t, 0 < t →
      intervalDomainM.integral (fun z => (u t z) ^ P) ≤ C) :
    IsPaper2Bounded intervalDomainM u := by
  let w : ℝ := 1 / 2
  have hw : 0 < w := by norm_num [w]
  have hw1 : w ≤ 1 := by norm_num [w]
  let R : ℝ :=
    (fullHeatShortConstant * w ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
        (C + 1) ^ (1 / P) +
      |p.χ₀| *
        (conjugateLpLinftyConstant Q *
          ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
          (w ^ (1 - conjugateLpLinftyTheta Q) /
            (1 - conjugateLpLinftyTheta Q))) +
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (w ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P)))
  apply IsPaper2Bounded.of_forall_ge_supNorm_le (T := 2 * w) (M := R)
  intro t ht
  let T : ℝ := t + 1
  let a : ℝ := t - w
  have hT : 0 < T := by dsimp [T]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hahT : a + w < T := by dsimp [a, T]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomainM p T u v :=
    hglobal.classical hT
  have hpowerT : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C :=
    fun τ hτ _ => hpower τ hτ
  change intervalDomainSupNorm (u t) ≤ R
  unfold intervalDomainSupNorm
  apply csSup_le
  · let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact ⟨|u t x₀|, ⟨x₀, rfl⟩⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  change |u t x| ≤ R
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith [hw]) ht
  have htT : t < T := by dsimp [T]; linarith
  rw [abs_of_pos (u_pos hsol ht0 htT x)]
  have hslice := solutionSlice_le_of_restart_affine_lp_general
    hsol ha hw.le hahT hP hQ hmQ hγP hpowerT hw le_rfl hw1 x.property
  have heq : intervalDomainLift (u (a + w)) x.1 = u t x := by
    dsimp [a]
    simp [intervalDomainLift]
  rw [← heq]
  simpa [R] using hslice
end Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.PDE (intervalNeumannResolverCoeff intervalNeumannResolverR)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration sourceCoeffQuadraticDecay_of_closedC2_neumann_slice)
open Chemotaxis.IntervalResolverSpatialC2 (resolverR_contDiffOn_Icc resolverR_summability)
open Chemotaxis.IntervalCosineSliceRegularity (intervalDomainCosineSlice_contDiffOn_Ioo intervalDomainCosineSlice_neumann_limit_left
  intervalDomainCosineSlice_neumann_limit_right)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On the physical closed interval, the zero-extended elliptic resolver agrees
with its global cosine-series representative. -/
theorem intervalDomainLift_resolverR_eq_cosineSeries_on_Icc
    (p : CM2Params) (u : intervalDomainPoint → ℝ) :
    Set.EqOn
      (intervalDomainLift (intervalNeumannResolverR p u))
      (fun x : ℝ ↦ ∑' k : ℕ,
        (intervalNeumannResolverCoeff p u k).re * cosineMode k x)
      (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  simp only [intervalDomainLift, dif_pos hx,
    Chemotaxis.IntervalResolverGradientTransfer.resolverR_apply_eq, cosineMode]
end Chemotaxis.Paper2
end
end

section
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainLaplacian intervalDomainChemotaxisDivM
  intervalDomain intervalDomainM)
open Chemotaxis.IntervalDomainExistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful positive-strip Cauchy theory supplies exactly the overlap
interface needed by canonical continuation. -/
theorem intervalMClassicalSolutionOverlapUniqueAt_of_paperPositive
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀) :
    IntervalMClassicalSolutionOverlapUniqueAt p u₀ := by
  intro T₁ T₂ d₁ d₂ t ht0 htT x
  exact Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classicalSolution_overlap_unique
    hu₀ d₁.sol d₂.sol d₁.trace d₂.trace t ht0 htT x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Restrict a faithful classical solution to a shorter positive horizon. -/
theorem isPaper2ClassicalSolution_intervalDomainM_mono
    {p : CM2Params} {Tshort Tlong : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hTshort : 0 < Tshort) (hTL : Tshort ≤ Tlong)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p Tlong u v) :
    IsPaper2ClassicalSolution intervalDomainM p Tshort u v :=
  IsPaper2ClassicalSolution.of_components hTshort
    (by
      change Chemotaxis.IntervalDomain.intervalDomainClassicalRegularity Tshort u v
      exact intervalDomainClassicalRegularity_mono hTL hsol.regularity)
    (fun _t _x ht0 htT => hsol.u_pos_prime ht0 (lt_of_lt_of_le htT hTL))
    (fun _t _x ht0 htT => hsol.v_nonneg ht0 (lt_of_lt_of_le htT hTL))
    (fun _t _x ht0 htT hx => hsol.pde_u ht0 (lt_of_lt_of_le htT hTL) hx)
    (fun _t _x ht0 htT hx => hsol.pde_v ht0 (lt_of_lt_of_le htT hTL) hx)
    (fun _t _x ht0 htT hx => hsol.neumann ht0 (lt_of_lt_of_le htT hTL) hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Reachability is downward closed. -/
theorem reachableClassicalHorizonM_mono
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ} {Tshort Tlong : ℝ}
    (hTshort : 0 < Tshort) (hTL : Tshort ≤ Tlong)
    (hreach : ReachableClassicalHorizonM p u₀ Tlong) :
    ReachableClassicalHorizonM p u₀ Tshort := by
  rcases hreach with ⟨_hTlong, u, v, hsol, htrace⟩
  exact ⟨hTshort, u, v,
    isPaper2ClassicalSolution_intervalDomainM_mono hTshort hTL hsol, htrace⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- An unbounded reachable set gives every positive finite horizon. -/
theorem reachableArbitrarilyLongM_of_not_bddAbove
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hnbdd : ¬ BddAbove (reachableClassicalHorizonSetM p u₀)) :
    ReachableArbitrarilyLongM p u₀ := by
  intro T hT
  obtain ⟨Tlong, hTlong, hlt⟩ := (not_bddAbove_iff.mp hnbdd) T
  exact reachableClassicalHorizonM_mono hT (le_of_lt hlt) hTlong
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Extensionality of the faithful nonlinear chemotaxis divergence at an
interior point. -/
theorem intervalDomainChemotaxisDivM_eq_of_pointwise_eq
    (p : CM2Params)
    {u U v V : intervalDomainPoint → ℝ}
    (hu : ∀ x : intervalDomainPoint, u x = U x)
    (hv : ∀ x : intervalDomainPoint, v x = V x)
    {x : intervalDomainPoint} (hx : x ∈ intervalDomainM.inside) :
    intervalDomainChemotaxisDivM p u v x =
      intervalDomainChemotaxisDivM p U V x := by
  change deriv
      (fun y : ℝ =>
        (intervalDomainLift u y) ^ p.m * deriv (intervalDomainLift v) y /
          (1 + intervalDomainLift v y) ^ p.β) x.1 =
    deriv
      (fun y : ℝ =>
        (intervalDomainLift U y) ^ p.m * deriv (intervalDomainLift V) y /
          (1 + intervalDomainLift V y) ^ p.β) x.1
  have hEqOn : Set.EqOn
      (fun y : ℝ =>
        (intervalDomainLift u y) ^ p.m * deriv (intervalDomainLift v) y /
          (1 + intervalDomainLift v y) ^ p.β)
      (fun y : ℝ =>
        (intervalDomainLift U y) ^ p.m * deriv (intervalDomainLift V) y /
          (1 + intervalDomainLift V y) ^ p.β)
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hy_inside :
        (⟨y, hyIcc⟩ : intervalDomainPoint) ∈ intervalDomainM.inside := hy
    have hlu : intervalDomainLift u y = intervalDomainLift U y :=
      Filter.EventuallyEq.eq_of_nhds
        (intervalDomainLift_eventuallyEq_of_pointwise_eq hu hy_inside)
    have hlv : intervalDomainLift v y = intervalDomainLift V y :=
      Filter.EventuallyEq.eq_of_nhds
        (intervalDomainLift_eventuallyEq_of_pointwise_eq hv hy_inside)
    have hdv : deriv (intervalDomainLift v) y = deriv (intervalDomainLift V) y :=
      Filter.EventuallyEq.deriv_eq
        (intervalDomainLift_eventuallyEq_of_pointwise_eq hv hy_inside)
    change intervalDomainLift u y ^ p.m * deriv (intervalDomainLift v) y /
        (1 + intervalDomainLift v y) ^ p.β =
      intervalDomainLift U y ^ p.m * deriv (intervalDomainLift V) y /
        (1 + intervalDomainLift V y) ^ p.β
    rw [hlu, hlv, hdv]
  exact Filter.EventuallyEq.deriv_eq
    (Set.EqOn.eventuallyEq_of_mem hEqOn (isOpen_Ioo.mem_nhds hx))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- `IsPaper2ClassicalSolution intervalDomainM` is local under pointwise
agreement on its open time slab. -/
theorem classicalSolutionLocalityUnderIooAgreement_intervalDomainM
    (p : CM2Params)
    {T : ℝ} {u v U V : ℝ → intervalDomainPoint → ℝ}
    (hT : 0 < T)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T U V)
    (hEq : ∀ t, 0 < t → t < T →
      ∀ x : intervalDomainPoint, u t x = U t x ∧ v t x = V t x) :
    IsPaper2ClassicalSolution intervalDomainM p T u v := by
  have huEq : ∀ t, 0 < t → t < T → u t = U t := by
    intro t ht0 htT
    funext x
    exact (hEq t ht0 htT x).1
  have hvEq : ∀ t, 0 < t → t < T → v t = V t := by
    intro t ht0 htT
    funext x
    exact (hEq t ht0 htT x).2
  refine IsPaper2ClassicalSolution.of_components hT ?_ ?_ ?_ ?_ ?_ ?_
  · change Chemotaxis.IntervalDomain.intervalDomainClassicalRegularity T u v
    exact intervalDomainClassicalRegularity_congr_Ioo
      hsol.regularity huEq hvEq
  · intro t x ht0 htT
    rw [huEq t ht0 htT]
    exact hsol.u_pos_prime ht0 htT
  · intro t x ht0 htT
    rw [hvEq t ht0 htT]
    exact hsol.v_nonneg ht0 htT
  · intro t x ht0 htT hx
    have htime := intervalDomainTimeDeriv_eq_of_Ioo_eq huEq ht0 htT x
    have htime' : deriv (fun s : ℝ => u s x) t =
        deriv (fun s : ℝ => U s x) t := by
      simpa [intervalDomain] using htime
    have hlap := intervalDomainLaplacian_eq_of_pointwise_eq
      (fun y => congrFun (huEq t ht0 htT) y) hx
    have hchem := intervalDomainChemotaxisDivM_eq_of_pointwise_eq p
      (fun y => congrFun (huEq t ht0 htT) y)
      (fun y => congrFun (hvEq t ht0 htT) y) hx
    have hpde := hsol.pde_u ht0 htT hx
    have huval : u t x = U t x := congrFun (huEq t ht0 htT) x
    change deriv (fun s : ℝ => u s x) t =
      intervalDomainLaplacian (u t) x -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) x +
          u t x * (p.a - p.b * (u t x) ^ p.α)
    change deriv (fun s : ℝ => U s x) t =
      intervalDomainLaplacian (U t) x -
        p.χ₀ * intervalDomainChemotaxisDivM p (U t) (V t) x +
          U t x * (p.a - p.b * (U t x) ^ p.α) at hpde
    rw [htime', hlap, hchem, huval]
    exact hpde
  · intro t x ht0 htT hx
    have hlap := intervalDomainLaplacian_eq_of_pointwise_eq
      (fun y => congrFun (hvEq t ht0 htT) y) hx
    have hpde := hsol.pde_v ht0 htT hx
    have huval : u t x = U t x := congrFun (huEq t ht0 htT) x
    have hvval : v t x = V t x := congrFun (hvEq t ht0 htT) x
    change (0 : ℝ) = intervalDomainLaplacian (v t) x -
      p.μ * v t x + p.ν * (u t x) ^ p.γ
    change (0 : ℝ) = intervalDomainLaplacian (V t) x -
      p.μ * V t x + p.ν * (U t x) ^ p.γ at hpde
    rw [hlap, hvval, huval]
    exact hpde
  · intro t x ht0 htT hx
    rw [huEq t ht0 htT, hvEq t ht0 htT]
    exact hsol.neumann ht0 htT hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The canonical glued branch agrees with every reachable witness on its
open lifespan. -/
theorem reachableArbitrarilyLongGluedM_eq_reachableData_of_overlapUnique
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hreach : ReachableArbitrarilyLongM p u₀)
    {T : ℝ} (d : ReachableClassicalSolutionDataM p u₀ T) :
    ∀ t, 0 < t → t < T → ∀ x : intervalDomainPoint,
      reachableArbitrarilyLongGluedUM hreach t x = d.u t x ∧
      reachableArbitrarilyLongGluedVM hreach t x = d.v t x := by
  intro t ht0 htT x
  let dshort : ReachableClassicalSolutionDataM p u₀ (t + 1) :=
    reachableClassicalSolutionDataMOfReach (hreach (t + 1) (by linarith))
  have ht_overlap : t < min (t + 1) T := lt_min (by linarith) htT
  have hsame := huniq dshort d t ht0 ht_overlap x
  constructor
  · simpa [reachableArbitrarilyLongGluedUM, ht0, dshort] using hsame.1
  · simpa [reachableArbitrarilyLongGluedVM, ht0, dshort] using hsame.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The canonical glued branch inherits the prescribed initial trace. -/
theorem reachableArbitrarilyLongGluedUM_initialTrace_of_overlapUnique
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hreach : ReachableArbitrarilyLongM p u₀) :
    InitialTrace intervalDomainM u₀ (reachableArbitrarilyLongGluedUM hreach) := by
  let d₁ : ReachableClassicalSolutionDataM p u₀ 1 :=
    reachableClassicalSolutionDataMOfReach (hreach 1 one_pos)
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := d₁.trace ε hε
  refine ⟨min δ 1, lt_min hδ_pos one_pos, ?_⟩
  intro t ht0 ht_lt
  have htδ : t < δ := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht1 : t < (1 : ℝ) := lt_of_lt_of_le ht_lt (min_le_right _ _)
  have hsame := reachableArbitrarilyLongGluedM_eq_reachableData_of_overlapUnique
    huniq hreach d₁ t ht0 ht1
  have hfun :
      (fun x : intervalDomainPoint =>
        reachableArbitrarilyLongGluedUM hreach t x - u₀ x) =
      (fun x : intervalDomainPoint => d₁.u t x - u₀ x) := by
    funext x
    rw [(hsame x).1]
  change Chemotaxis.IntervalDomain.intervalDomainSupNorm
    (fun x : intervalDomainPoint =>
      reachableArbitrarilyLongGluedUM hreach t x - u₀ x) < ε
  rw [hfun]
  simpa [intervalDomainM] using hδ_bound t ht0 htδ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Arbitrarily long faithful solutions glue to one genuine global classical
pair; no arbitrary post-horizon tail is reused. -/
theorem globalSolutionM_of_reachableArbitrarilyLong_of_overlapUniqueAt
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hreach : ReachableArbitrarilyLongM p u₀) :
    ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2GlobalClassicalSolution intervalDomainM p u v ∧
      InitialTrace intervalDomainM u₀ u := by
  let u := reachableArbitrarilyLongGluedUM hreach
  let v := reachableArbitrarilyLongGluedVM hreach
  refine ⟨u, v, ?_, ?_⟩
  · intro T hT
    let dT : ReachableClassicalSolutionDataM p u₀ T :=
      reachableClassicalSolutionDataMOfReach (hreach T hT)
    refine classicalSolutionLocalityUnderIooAgreement_intervalDomainM
      p hT dT.sol ?_
    intro t ht0 htT x
    exact reachableArbitrarilyLongGluedM_eq_reachableData_of_overlapUnique
      huniq hreach dT t ht0 htT x
  · exact reachableArbitrarilyLongGluedUM_initialTrace_of_overlapUnique
      huniq hreach
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainM intervalDomainClassicalRegularity)
open Chemotaxis.IntervalDomainExistence
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful general-`m` classical predicate is likewise determined by
its strict positive subhorizons. -/
theorem isPaper2ClassicalSolution_intervalDomainM_of_strict_subhorizons
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hT : 0 < T)
    (hsub : ∀ S, 0 < S → S < T →
      IsPaper2ClassicalSolution intervalDomainM p S u v) :
    IsPaper2ClassicalSolution intervalDomainM p T u v := by
  refine IsPaper2ClassicalSolution.of_components hT
    (intervalDomainClassicalRegularity_of_strict_subhorizons hT
      (fun S hS0 hST => (hsub S hS0 hST).regularity)) ?_ ?_ ?_ ?_ ?_
  · intro t x ht0 htT
    let S : ℝ := (t + T) / 2
    exact (hsub S (by dsimp [S]; linarith) (by dsimp [S]; linarith)).u_pos_prime
      ht0 (by dsimp [S]; linarith)
  · intro t x ht0 htT
    let S : ℝ := (t + T) / 2
    exact (hsub S (by dsimp [S]; linarith) (by dsimp [S]; linarith)).v_nonneg
      ht0 (by dsimp [S]; linarith)
  · intro t x ht0 htT hx
    let S : ℝ := (t + T) / 2
    exact (hsub S (by dsimp [S]; linarith) (by dsimp [S]; linarith)).pde_u
      ht0 (by dsimp [S]; linarith) hx
  · intro t x ht0 htT hx
    let S : ℝ := (t + T) / 2
    exact (hsub S (by dsimp [S]; linarith) (by dsimp [S]; linarith)).pde_v
      ht0 (by dsimp [S]; linarith) hx
  · intro t x ht0 htT hx
    let S : ℝ := (t + T) / 2
    exact (hsub S (by dsimp [S]; linarith) (by dsimp [S]; linarith)).neumann
      ht0 (by dsimp [S]; linarith) hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem reachable_le_finiteMaximalReachableHorizonM
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    {T : ℝ} (hreach : ReachableClassicalHorizonM p u₀ T) :
    T ≤ finiteMaximalReachableHorizonM p u₀ := by
  exact le_csSup hbdd hreach
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem finiteMaximalReachableHorizonM_pos
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty) :
    0 < finiteMaximalReachableHorizonM p u₀ := by
  obtain ⟨T, hT⟩ := hne
  exact lt_of_lt_of_le hT.1
    (reachable_le_finiteMaximalReachableHorizonM hbdd hT)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem not_reachablePast_finiteMaximalReachableHorizonM
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀)) :
    ¬ ReachablePastM p u₀ (finiteMaximalReachableHorizonM p u₀) := by
  rintro ⟨T', hlt, hreach⟩
  exact (not_lt_of_ge
    (reachable_le_finiteMaximalReachableHorizonM hbdd hreach)) hlt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem boundedReachableGluedM_eq_reachableData_of_overlapUnique
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty)
    {T : ℝ} (d : ReachableClassicalSolutionDataM p u₀ T) :
    ∀ t, 0 < t → t < T → ∀ x : intervalDomainPoint,
      boundedReachableGluedUM hbdd hne t x = d.u t x ∧
      boundedReachableGluedVM hbdd hne t x = d.v t x := by
  intro t ht0 htT x
  have hTle : T ≤ finiteMaximalReachableHorizonM p u₀ :=
    reachable_le_finiteMaximalReachableHorizonM hbdd
      ⟨d.T_pos, d.u, d.v, d.sol, d.trace⟩
  have htmax : t < finiteMaximalReachableHorizonM p u₀ :=
    lt_of_lt_of_le htT hTle
  let dpick := pickReachableAboveDataM hbdd hne htmax
  have htpick : t < (pickReachableAboveM hbdd hne htmax).1 :=
    (pickReachableAboveM hbdd hne htmax).2.2
  have hsame := huniq dpick d t ht0 (lt_min htpick htT) x
  constructor
  · have hglue : boundedReachableGluedUM hbdd hne t x = dpick.u t x := by
      unfold boundedReachableGluedUM
      simp only [ht0, htmax, and_self, dite_true, dpick,
        pickReachableAboveDataM]
    rw [hglue]
    exact hsame.1
  · have hglue : boundedReachableGluedVM hbdd hne t x = dpick.v t x := by
      unfold boundedReachableGluedVM
      simp only [ht0, htmax, and_self, dite_true, dpick,
        pickReachableAboveDataM]
    rw [hglue]
    exact hsame.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem boundedReachableGluedM_isClassical_on_strict_subhorizon
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty)
    {S : ℝ} (hS0 : 0 < S)
    (hSmax : S < finiteMaximalReachableHorizonM p u₀) :
    IsPaper2ClassicalSolution intervalDomainM p S
      (boundedReachableGluedUM hbdd hne)
      (boundedReachableGluedVM hbdd hne) := by
  let Tpick : ℝ := (pickReachableAboveM hbdd hne hSmax).1
  let d : ReachableClassicalSolutionDataM p u₀ Tpick :=
    pickReachableAboveDataM hbdd hne hSmax
  have hST : S < Tpick := (pickReachableAboveM hbdd hne hSmax).2.2
  refine classicalSolutionLocalityUnderIooAgreement_intervalDomainM p hS0
    (isPaper2ClassicalSolution_intervalDomainM_mono hS0 (le_of_lt hST) d.sol) ?_
  intro t ht0 htS x
  exact boundedReachableGluedM_eq_reachableData_of_overlapUnique
    huniq hbdd hne d t ht0 (lt_trans htS hST) x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem boundedReachableGluedM_initialTrace_of_overlapUnique
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty) :
    InitialTrace intervalDomainM u₀ (boundedReachableGluedUM hbdd hne) := by
  obtain ⟨T, hreach⟩ := hne
  have hne_again : (reachableClassicalHorizonSetM p u₀).Nonempty :=
    ⟨T, hreach⟩
  let d : ReachableClassicalSolutionDataM p u₀ T :=
    reachableClassicalSolutionDataMOfReach hreach
  intro ε hε
  obtain ⟨δ, hδ, htr⟩ := d.trace ε hε
  refine ⟨min δ T, lt_min hδ d.T_pos, ?_⟩
  intro t ht0 htmin
  have htδ : t < δ := lt_of_lt_of_le htmin (min_le_left _ _)
  have htT : t < T := lt_of_lt_of_le htmin (min_le_right _ _)
  have hsame := boundedReachableGluedM_eq_reachableData_of_overlapUnique
    huniq hbdd hne_again d t ht0 htT
  have hfun :
      (fun x : intervalDomainPoint =>
        boundedReachableGluedUM hbdd hne_again t x - u₀ x) =
      (fun x : intervalDomainPoint => d.u t x - u₀ x) := by
    funext x
    rw [(hsame x).1]
  change Chemotaxis.IntervalDomain.intervalDomainSupNorm
    (fun x : intervalDomainPoint =>
      boundedReachableGluedUM hbdd hne_again t x - u₀ x) < ε
  rw [hfun]
  simpa [intervalDomainM] using htr t ht0 htδ
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The bounded reachable supremum itself is realized by a faithful classical
solution and the original trace. -/
theorem realize_at_finiteMaximalReachableHorizonM_of_overlapUnique
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀)
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty) :
    ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2ClassicalSolution intervalDomainM p
        (finiteMaximalReachableHorizonM p u₀) u v ∧
      InitialTrace intervalDomainM u₀ u := by
  let u := boundedReachableGluedUM hbdd hne
  let v := boundedReachableGluedVM hbdd hne
  have hT := finiteMaximalReachableHorizonM_pos hbdd hne
  refine ⟨u, v, ?_, ?_⟩
  · exact isPaper2ClassicalSolution_intervalDomainM_of_strict_subhorizons hT
      (fun S hS0 hSmax =>
        boundedReachableGluedM_isClassical_on_strict_subhorizon
          huniq hbdd hne hS0 hSmax)
  · exact boundedReachableGluedM_initialTrace_of_overlapUnique
      huniq hbdd hne
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_integrable_of_pos_slice chemFluxMLifted_continuousOn_Icc_of_pos_slice
  chemFluxMLifted_continuous_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Open-interval corollary of the endpoint-closed chemotaxis Hessian theorem. -/
theorem conjugateMildM_chemDuhamel_secondDeriv_continuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) y) x)
      (Set.Ioo (0 : ℝ) 1) :=
  (conjugateMildM_chemDuhamel_secondDeriv_continuousOn_Icc
    D hu₀ hu₀_meas ht htT).mono Set.Ioo_subset_Icc_self
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13StrictGlobalBoundedness
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A fixed autonomous damping inequality plus a finite initial-window bound
gives one power bound for every positive time. -/
theorem lp_power_bounded_global_of_linear_damping_and_initial_window
    {p : CM2Params} {P D : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hP : 1 < P)
    (hdamp : ∀ t, 0 < t →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤ D)
    (hearly : LpPowerBoundedBefore intervalDomainM P 2 u) :
    ∃ C, ∀ t, 0 < t →
      intervalDomainM.integral (fun x => (u t x) ^ P) ≤ C := by
  obtain ⟨Clate, hlate⟩ :=
    lp_power_bounded_global_after_one_of_linear_damping hglobal hP hdamp
  obtain ⟨Cearly, hearlyBound⟩ := hearly
  refine ⟨max Cearly Clate, ?_⟩
  intro t ht0
  by_cases ht2 : t < 2
  · exact (hearlyBound t ht0 ht2).trans (le_max_left _ _)
  · have ht1 : 1 ≤ t := by linarith
    exact (hlate t ht1).trans (le_max_right _ _)
end Chemotaxis.Paper2.IntervalDomainTheorem13StrictGlobalBoundedness
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Open-interval corollary of the endpoint-closed reaction Hessian theorem. -/
theorem conjugateMildM_logisticDuhamel_secondDeriv_continuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) x)
      (Set.Ioo (0 : ℝ) 1) :=
  (conjugateMildM_logisticDuhamel_secondDeriv_continuousOn_Icc
    D hu₀ hu₀_meas ht htT).mono Set.Ioo_subset_Icc_self
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every positive-time faithful mild slice has a genuine second spatial
derivative at each interior point. -/
theorem conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ deriv (intervalDomainLift (D.u t)) y)
      ((∫ z, deriv (fun y ↦ deriv
          (fun w ↦ intervalNeumannFullKernel t w z) y) x *
            intervalDomainLift u₀ z ∂(intervalMeasure 1))
        + (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalConjugateKernelOperator (t - s)
              (chemFluxMLifted p (D.u s)) z) y) x)
        + ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) z) y) x)
      x := by
  let I : ℝ → ℝ := fun y ↦
    deriv (fun z ↦ intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y
  let Cleg : ℝ → ℝ := fun y ↦
    ∫ s in (0 : ℝ)..t, deriv
      (fun z ↦ intervalConjugateKernelOperator (t - s)
        (chemFluxMLifted p (D.u s)) z) y
  let Rleg : ℝ → ℝ := fun y ↦
    ∫ s in (0 : ℝ)..t, deriv
      (fun z ↦ intervalFullSemigroupOperator (t - s)
        (logisticLifted p (D.u s)) z) y
  let rhs : ℝ → ℝ := fun y ↦ I y + (-p.χ₀) * Cleg y + Rleg y
  have hinit :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
      ht hu₀_meas hu₀ x
  have hchem := conjugateMildM_chemDuhamel_deriv_hasDerivAt_interior
    D hu₀ hu₀_meas ht htT hx
  have hreact := conjugateMildM_logisticDuhamel_deriv_hasDerivAt_interior
    D hu₀ hu₀_meas ht htT hx
  have hrhs : HasDerivAt rhs
      ((∫ z, deriv (fun y ↦ deriv
          (fun w ↦ intervalNeumannFullKernel t w z) y) x *
            intervalDomainLift u₀ z ∂(intervalMeasure 1))
        + (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalConjugateKernelOperator (t - s)
              (chemFluxMLifted p (D.u s)) z) y) x)
        + ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
            (fun z ↦ intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) z) y) x) x := by
    dsimp [rhs, I, Cleg, Rleg]
    exact (hinit.add (hchem.const_mul (-p.χ₀))).add hreact
  have hev : (fun y ↦ deriv (intervalDomainLift (D.u t)) y) =ᶠ[nhds x] rhs := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hwhole := conjugateMildM_intervalDomainLift_hasDerivAt_interior
      D hu₀ hu₀_meas (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        ht htT hy
    have hinit_first :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_fst
        ht hu₀_meas hu₀ y
    dsimp [rhs, I, Cleg, Rleg]
    rw [hwhole.deriv, hinit_first.deriv]
  exact hev.hasDerivAt_iff.mpr hrhs
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded) in
/-- The genuine second spatial derivative of every positive-time faithful
mild slice is continuous on the open physical interval. -/
theorem conjugateMildM_intervalDomainLift_secondDeriv_continuousOn_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ deriv (fun y ↦ deriv (intervalDomainLift (D.u t)) y) x)
      (Set.Ioo (0 : ℝ) 1) := by
  let I₂ : ℝ → ℝ := fun x ↦ deriv (fun y ↦ deriv
    (fun z ↦ intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x
  let C₂ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
    (fun z ↦ intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) y) x
  let R₂ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
    (fun z ↦ intervalFullSemigroupOperator (t - s)
      (logisticLifted p (D.u s)) z) y) x
  let rhs : ℝ → ℝ := fun x ↦ I₂ x + (-p.χ₀) * C₂ x + R₂ x
  have hu₀_int : Integrable (intervalDomainLift u₀) (intervalMeasure 1) :=
    Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound hu₀_meas hu₀
  have hinit : ContinuousOn I₂ (Set.Ioo (0 : ℝ) 1) := by
    exact
      (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded
        ht hu₀_int hu₀).mono Set.Ioo_subset_Icc_self
  have hchem : ContinuousOn C₂ (Set.Ioo (0 : ℝ) 1) := by
    exact conjugateMildM_chemDuhamel_secondDeriv_continuousOn
      D hu₀ hu₀_meas ht htT
  have hreact : ContinuousOn R₂ (Set.Ioo (0 : ℝ) 1) := by
    exact conjugateMildM_logisticDuhamel_secondDeriv_continuousOn
      D hu₀ hu₀_meas ht htT
  have hrhs : ContinuousOn rhs (Set.Ioo (0 : ℝ) 1) := by
    dsimp [rhs]
    exact (hinit.add (continuousOn_const.mul hchem)).add hreact
  have heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun y ↦ deriv (intervalDomainLift (D.u t)) y) x = rhs x := by
    intro x hx
    have hwhole := conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
      D hu₀ hu₀_meas ht htT hx
    have hinit_deriv :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
        ht hu₀_meas hu₀ x
    dsimp [rhs, I₂, C₂, R₂]
    rw [hwhole.deriv, hinit_deriv.deriv]
  exact hrhs.congr (fun x hx ↦ heq x hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every positive-time faithful mild slice is spatially `C²` on the open
physical interval, with no regularity premise beyond the mild-solution data
and the original bounded measurable datum. -/
theorem conjugateMildM_intervalDomainLift_contDiffOn_two_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Ioo (0 : ℝ) 1) := by
  have hdiff : DifferentiableOn ℝ (intervalDomainLift (D.u t))
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact (conjugateMildM_intervalDomainLift_hasDerivAt_interior
      D hu₀ hu₀_meas (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        ht htT hx).differentiableAt.differentiableWithinAt
  have hderiv_diff : DifferentiableOn ℝ
      (fun x ↦ deriv (intervalDomainLift (D.u t)) x)
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact (conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
      D hu₀ hu₀_meas ht htT hx).differentiableAt.differentiableWithinAt
  have hsecond_cont :=
    conjugateMildM_intervalDomainLift_secondDeriv_continuousOn_interior
      D hu₀ hu₀_meas ht htT
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hdiff, ?_, ?_⟩
  · norm_num
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hderiv_diff, ?_, ?_⟩
  · norm_num
  exact contDiffOn_zero.mpr hsecond_cont
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Closed spatial `C²` together with the endpoint ordinary-derivative values
required by the classical-regularity record. -/
theorem conjugateMildM_intervalDomainLift_closedC2_endpointDerivs
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (D.u t)) 0 = 0 ∧
      deriv (intervalDomainLift (D.u t)) 1 = 0 := by
  exact ⟨conjugateMildM_intervalDomainLift_contDiffOn_two_closed
      D hu₀ hu₀_meas ht htT,
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_zero _,
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_one _⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainTheorem13StrictGlobalBoundedness
open Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A global slow-diffusion solution has one uniform finite-power bound at an
exponent strictly above every exponent needed by the affine restart. -/
theorem exists_high_slow_lp_power_bounded_global
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm1 : p.m < 1) :
    ∃ P : ℝ, max 1 (max p.m p.γ) < P ∧
      ∃ C : ℝ, ∀ t, 0 < t →
        intervalDomainM.integral (fun x => (u t x) ^ P) ≤ C := by
  obtain ⟨steps, P, hPdef, hP⟩ :=
    exists_slow_descent_exponent_above hm1 (max 1 (max p.m p.γ))
  have hPone : 1 < P := lt_of_le_of_lt (le_max_left _ _) hP
  obtain ⟨D, _hD, hdamp⟩ := slow_lp_energy_damping_global
    hguard hu₀ hglobal htrace hbeta hm1 hPdef hPone
  have hearly : LpPowerBoundedBefore intervalDomainM P 2 u :=
    slow_lp_power_bounded_before hguard hu₀
      (hglobal.classical (by norm_num)) htrace hbeta hm1 hPdef hPone
  obtain ⟨C, hpower⟩ :=
    lp_power_bounded_global_of_linear_damping_and_initial_window
      hglobal hPone hdamp hearly
  exact ⟨P, hP, C, hpower⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The paper-faithful slow-diffusion global trajectory is eventually
uniformly bounded.  The endpoint uses `Q=P/m`; positivity of `m` and the
chosen inequality `P>m` make this a genuine smoothing exponent. -/
theorem slow_bounded_global
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm1 : p.m < 1) :
    IsPaper2Bounded intervalDomainM u := by
  obtain ⟨P, hP, C, hpower⟩ :=
    exists_high_slow_lp_power_bounded_global
      hguard hu₀ hglobal htrace hbeta hm1
  let Q : ℝ := P / p.m
  have hPone : 1 < P := lt_of_le_of_lt (le_max_left _ _) hP
  have hmP : p.m < P :=
    lt_of_le_of_lt
      ((le_max_left p.m p.γ).trans
        (le_max_right (1 : ℝ) (max p.m p.γ))) hP
  have hQ : 1 < Q := by
    dsimp [Q]
    exact (lt_div_iff₀ p.hm).2 (by simpa using hmP)
  have hmQ : p.m * Q = P := by
    dsimp [Q]
    field_simp [p.hm.ne']
  have hγP : p.γ ≤ P :=
    (le_max_right p.m p.γ).trans
      ((le_max_right (1 : ℝ) (max p.m p.γ)).trans hP.le)
  exact boundedGlobal_of_lp_restarted_affine_general
    hglobal hPone hQ hmQ hγP hpower
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.PDE (intervalNeumannResolverCoeff intervalNeumannResolverR)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration sourceCoeffQuadraticDecay_of_closedC2_neumann_slice)
open Chemotaxis.IntervalResolverSpatialC2 (resolverR_contDiffOn_Icc resolverR_summability)
open Chemotaxis.IntervalCosineSliceRegularity (intervalDomainCosineSlice_contDiffOn_Ioo intervalDomainCosineSlice_neumann_limit_left
  intervalDomainCosineSlice_neumann_limit_right)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Interior spatial C2 regularity of the elliptically coupled chemical
concentration attached to every positive-time faithful mild slice. -/
theorem conjugateMildM_coupledChemical_contDiffOn_two_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (coupledChemicalConcentration p D.u t))
      (Set.Ioo (0 : ℝ) 1) := by
  change ContDiffOn ℝ 2
    (intervalDomainLift (intervalNeumannResolverR p (D.u t)))
    (Set.Ioo (0 : ℝ) 1)
  have hdecay := conjugateMildM_sourceCoeffQuadraticDecay
    D hu₀ hu₀_meas ht htT
  exact intervalDomainCosineSlice_contDiffOn_Ioo
    (resolverR_summability hdecay)
    (intervalDomainLift_resolverR_eq_cosineSeries_on_Icc p (D.u t))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Genuine one-sided homogeneous Neumann limits for the elliptically coupled
chemical concentration. -/
theorem conjugateMildM_coupledChemical_neumannLimits
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    Tendsto
        (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Tendsto
        (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  change Tendsto
        (deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Tendsto
        (deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)
  have hdecay := conjugateMildM_sourceCoeffQuadraticDecay
    D hu₀ hu₀_meas ht htT
  have hagree :=
    intervalDomainLift_resolverR_eq_cosineSeries_on_Icc p (D.u t)
  exact ⟨intervalDomainCosineSlice_neumann_limit_left
      (resolverR_summability hdecay) hagree,
    intervalDomainCosineSlice_neumann_limit_right
      (resolverR_summability hdecay) hagree⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Closed spatial C2 regularity and the ordinary endpoint derivative package
for the elliptically coupled chemical concentration.  The genuine boundary
content is supplied separately by `conjugateMildM_coupledChemical_neumannLimits`;
the two ordinary endpoint values use the repository's zero-extension
convention. -/
theorem conjugateMildM_coupledChemical_closedC2_endpointDerivs
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2
        (intervalDomainLift (coupledChemicalConcentration p D.u t))
        (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 0 = 0 ∧
      deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 1 = 0 := by
  change ContDiffOn ℝ 2
        (intervalDomainLift (intervalNeumannResolverR p (D.u t)))
        (Set.Icc (0 : ℝ) 1) ∧
      deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))) 0 = 0 ∧
      deriv (intervalDomainLift (intervalNeumannResolverR p (D.u t))) 1 = 0
  have hdecay := conjugateMildM_sourceCoeffQuadraticDecay
    D hu₀ hu₀_meas ht htT
  refine ⟨(resolverR_contDiffOn_Icc hdecay).congr
      (intervalDomainLift_resolverR_eq_cosineSeries_on_Icc p (D.u t)),
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_zero _,
    Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_one _⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful mild solution and its elliptic resolver jointly discharge the
interior spatial-C2 field of `IntervalClassicalRegularityAtoms`. -/
theorem conjugateMildM_coupled_interiorC2
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1)) :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T →
      ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Ioo (0 : ℝ) 1) ∧
        ContDiffOn ℝ 2
          (intervalDomainLift (coupledChemicalConcentration p D.u t))
          (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  exact ⟨conjugateMildM_intervalDomainLift_contDiffOn_two_interior
      D hu₀ hu₀_meas ht.1 ht.2.le,
    conjugateMildM_coupledChemical_contDiffOn_two_interior
      D hu₀ hu₀_meas ht.1 ht.2.le⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful mild solution and its elliptic resolver jointly discharge the
genuine one-sided Neumann-limit field of `IntervalClassicalRegularityAtoms`. -/
theorem conjugateMildM_coupled_neumannLimits
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1)) :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T →
      (Tendsto (deriv (intervalDomainLift (D.u t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Tendsto (deriv (intervalDomainLift (D.u t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) ∧
      (Tendsto
          (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Tendsto
          (deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) := by
  intro t ht
  exact ⟨conjugateMildM_intervalDomainLift_neumannLimits
      D hu₀ hu₀_meas ht.1 ht.2.le,
    conjugateMildM_coupledChemical_neumannLimits
      D hu₀ hu₀_meas ht.1 ht.2.le⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The faithful mild solution and its elliptic resolver jointly discharge the
closed spatial-C2 field of `IntervalClassicalRegularityAtoms`. -/
theorem conjugateMildM_coupled_closedC2
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1)) :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) D.T →
      (ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1) ∧
          deriv (intervalDomainLift (D.u t)) 0 = 0 ∧
          deriv (intervalDomainLift (D.u t)) 1 = 0) ∧
        (ContDiffOn ℝ 2
            (intervalDomainLift (coupledChemicalConcentration p D.u t))
            (Set.Icc (0 : ℝ) 1) ∧
          deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 0 = 0 ∧
          deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) 1 = 0) := by
  intro t ht
  exact ⟨conjugateMildM_intervalDomainLift_closedC2_endpointDerivs
      D hu₀ hu₀_meas ht.1 ht.2.le,
    conjugateMildM_coupledChemical_closedC2_endpointDerivs
      D hu₀ hu₀_meas ht.1 ht.2.le⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure intervalDomainConstExtend
  constExtend_continuous constExtend_eq_lift_on_Icc semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem constExtend_eq_apply_unitClip_from_766c08f4b5
    (f : intervalDomainPoint → ℝ) (y : ℝ) :
    intervalDomainConstExtend f y = f (unitClip y) := by
  unfold intervalDomainConstExtend unitClip
  by_cases h0 : y ≤ 0
  · simp only [dif_pos h0]
    congr 1
    apply Subtype.ext
    simp [min_eq_left (h0.trans zero_le_one), max_eq_left h0]
  · simp only [dif_neg h0]
    by_cases h1 : 1 ≤ y
    · simp only [dif_pos h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_right h1]
    · simp only [dif_neg h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_left (le_of_not_ge h1), max_eq_right (le_of_not_ge h0)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The actual lifted logistic source is jointly continuous on the faithful
strict-positive-time closed spatial slab. -/
theorem conjugateMildM_logisticLifted_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry (fun t : ℝ => logisticLifted p (D.u t)))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hu := conjugateMildM_jointValue_u D hu₀_bound hu₀_meas
  have hpoly : ContinuousOn
      (fun q : ℝ × ℝ =>
        intervalDomainLift (D.u q.1) q.2 *
          (p.a - p.b * intervalDomainLift (D.u q.1) q.2 ^ p.α))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hu.mul (continuousOn_const.sub
      (continuousOn_const.mul
        (hu.rpow_const (fun _ _ => Or.inr p.hα.le))))
  refine hpoly.congr ?_
  intro q hq
  have hx := (Set.mem_prod.mp hq).2
  simp [Function.uncurry, logisticLifted, intervalLogisticSource,
    intervalDomainLift, hx]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The cutoff constant-extension source is jointly measurable on all of
space-time. -/
theorem conjugateMildMLogisticConstCutoff_measurable
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    Measurable (Function.uncurry (conjugateMildMLogisticConstCutoff D)) := by
  have hsource : Measurable
      (fun q : ℝ × ℝ => logisticLifted p (D.u q.1) q.2) :=
    logisticLifted_joint_measurable_of_hasJoint D.hmeas
  have hclipMap : Continuous
      (fun q : ℝ × ℝ => (q.1, (unitClip q.2).1)) :=
    continuous_fst.prodMk
      (continuous_subtype_val.comp (unitClip_continuous.comp continuous_snd))
  have hcomp : Measurable
      (fun q : ℝ × ℝ => logisticLifted p (D.u q.1) (unitClip q.2).1) :=
    hsource.comp hclipMap.measurable
  have htime : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ D.T} :=
    (isOpen_Ioi.preimage continuous_fst).measurableSet.inter
      (isClosed_Iic.preimage continuous_fst).measurableSet
  have hite : Measurable
      (fun q : ℝ × ℝ =>
        if 0 < q.1 ∧ q.1 ≤ D.T then
          logisticLifted p (D.u q.1) (unitClip q.2).1 else 0) :=
    Measurable.ite htime hcomp measurable_const
  convert hite using 1
  funext q
  by_cases hwin : 0 < q.1 ∧ q.1 ≤ D.T
  · change
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u q.1)) q.2
       else 0) =
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        logisticLifted p (D.u q.1) (unitClip q.2).1 else 0)
    rw [if_pos hwin, if_pos hwin, _root_.Chemotaxis.Paper2.constExtend_eq_apply_unitClip_from_766c08f4b5]
    simp [logisticLifted, intervalDomainLift]
  · change
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u q.1)) q.2
       else 0) =
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        logisticLifted p (D.u q.1) (unitClip q.2).1 else 0)
    simp [hwin]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every spatial slice of the cutoff representative is globally continuous. -/
theorem conjugateMildMLogisticConstCutoff_continuous
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Continuous (conjugateMildMLogisticConstCutoff D s) := by
  intro s
  by_cases hwin : 0 < s ∧ s ≤ D.T
  · change Continuous (fun y =>
      if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0)
    simp only [hwin]
    apply constExtend_continuous
    have hu : Continuous (D.u s) := D.hcont s hwin.1 hwin.2
    unfold intervalLogisticSource
    exact hu.mul (continuous_const.sub
      (continuous_const.mul (hu.rpow_const (fun _ => Or.inr p.hα.le))))
  · change Continuous (fun y =>
      if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0)
    simpa only [hwin, if_false] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global uniform bound for the cutoff representative. -/
theorem conjugateMildMLogisticConstCutoff_bound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s y, |conjugateMildMLogisticConstCutoff D s y| ≤
      D.M * (p.a + p.b * D.M ^ p.α) := by
  intro s y
  by_cases hwin : 0 < s ∧ s ≤ D.T
  · change
      |if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0| ≤ _
    rw [if_pos hwin, _root_.Chemotaxis.Paper2.constExtend_eq_apply_unitClip_from_766c08f4b5]
    have hbound := Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
      p D.hM (fun z => D.hbound s hwin.1 hwin.2 z) (unitClip y).1
    simpa [logisticLifted, intervalDomainLift, (unitClip y).2] using hbound
  · change
      |if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0| ≤ _
    rw [if_neg hwin, abs_zero]
    exact logisticCutoffSource_boundConst_nonneg (p := p) D.hM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Integrability of every cutoff representative slice against the physical
interval measure. -/
theorem conjugateMildMLogisticConstCutoff_integrable
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Integrable (conjugateMildMLogisticConstCutoff D s)
      (intervalMeasure 1) := by
  intro s
  exact (conjugateMildMLogisticConstCutoff_continuous D s).continuousOn.integrableOn_Icc
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalCoupledRegularityBootstrap
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The `u`-side time-slice regularity encoded by a genuine closed-space
joint time derivative. -/
theorem ResolverTimeFromJointUTData.u_timeSlices
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut)
    (X : intervalDomainPoint) :
    (∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun s : ℝ => u s X) t) ∧
    ContinuousOn
      (fun t : ℝ => deriv (fun s : ℝ => u s X) t)
      (Set.Ioo (0 : ℝ) T) := by
  have hfun :
      (fun s : ℝ => intervalDomainLift (u s) X.1) =
        (fun s : ℝ => u s X) := by
    funext s
    simp [intervalDomainLift]
  have hut_cont : ContinuousOn (fun t : ℝ => ut t X.1)
      (Set.Ioo (0 : ℝ) T) := by
    exact H.jointTimeDeriv.comp
      (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => Set.mem_prod.mpr ⟨ht, X.2⟩)
  refine ⟨?_, hut_cont.congr ?_⟩
  · intro t ht
    have hderiv := H.hasTimeDeriv t ht X.1 X.2
    rw [hfun] at hderiv
    exact hderiv.differentiableAt
  · intro t ht
    have hderiv := H.hasTimeDeriv t ht X.1 X.2
    rw [hfun] at hderiv
    exact hderiv.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The literal lifted `u_t` field is jointly continuous up to both spatial
endpoints. -/
theorem ResolverTimeFromJointUTData.u_timeDeriv_jointContinuousOn_closed
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine H.jointTimeDeriv.congr ?_
  intro q hq
  obtain ⟨ht, hx⟩ := Set.mem_prod.mp hq
  simpa [Function.uncurry] using
    (H.hasTimeDeriv q.1 ht q.2 hx).deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Interior restriction of the genuine lifted `u_t` continuity theorem. -/
theorem ResolverTimeFromJointUTData.u_timeDeriv_jointContinuousOn_interior
    {T : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    {ut : ℝ → ℝ → ℝ} (H : ResolverTimeFromJointUTData T u ut) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) :=
  H.u_timeDeriv_jointContinuousOn_closed.mono
    (Set.prod_mono_right Set.Ioo_subset_Icc_self)
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (constExtend_eq_lift_on_Icc intervalDomainConstExtend intervalDomainLift intervalDomainPoint
  intervalMeasure semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Away from zero lag, the literal Hessian of a fixed full-semigroup slice
is jointly continuous in lag and closed physical space. -/
theorem intervalFullSemigroupOperator_secondDeriv_jointContinuousOn_Ioi_Icc
    {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator q.1 h z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hspec :=
    Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatSecondValue_continuousOn_Ioi_prod
      hM
  refine (hspec.mono (Set.prod_mono (fun _ hq ↦ hq) (fun _ _ ↦ Set.mem_univ _))).congr ?_
  intro q hq
  exact intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
    hq.1 hh hM hq.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint positive-lag continuity of the literal Hessian of a lifted subtype
datum.  The zero-extension is never treated as continuous: the semigroup is
first replaced by the continuous clipped extension, which agrees with it on
the whole support of the interval measure. -/
theorem intervalFullSemigroupOperator_lift_secondDeriv_jointContinuousOn_Ioi_Icc
    {u₀ : intervalDomainPoint → ℝ} (hu₀ : Continuous u₀) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
          (intervalDomainLift u₀) z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  let f : ℝ → ℝ := fun y ↦ u₀ (unitClip y)
  have hf : Continuous f := hu₀.comp unitClip_continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let C : ℝ := max B 0
  have hC : 0 ≤ C := le_max_right B 0
  have hf_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ C := by
    intro y hy
    have hyB := hB y hy
    rw [Real.norm_eq_abs] at hyB
    exact hyB.trans (le_max_left B 0)
  have hcoeff : ∀ n, |cosineCoeffs f n| ≤ 2 * C :=
    Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_abs_le_of_continuous_bounded
      hf.continuousOn hC hf_bound
  have hbase :=
    intervalFullSemigroupOperator_secondDeriv_jointContinuousOn_Ioi_Icc
      hf hcoeff
  have hlift_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift u₀ y = f y := by
    intro y hy
    simp [f, intervalDomainLift, hy, unitClip_of_mem hy]
  have hsemigroup : ∀ r z,
      intervalFullSemigroupOperator r (intervalDomainLift u₀) z =
        intervalFullSemigroupOperator r f z := by
    intro r z
    exact intervalFullSemigroupOperator_congr_on_Icc hlift_eq z
  refine hbase.congr ?_
  intro q _hq
  have hspace :
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
        (intervalDomainLift u₀) z) =
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1 f z) := by
    funext z
    exact hsemigroup q.1 z
  change deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
        (intervalDomainLift u₀) z) y) q.2 =
    deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalFullSemigroupOperator q.1 f z) y) q.2
  rw [hspace]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- An arbitrary positive full-semigroup step composed after a positive
conjugate step agrees with the summed conjugate step on a genuine
neighbourhood of every physical endpoint. -/
theorem intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc_of_add
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (fun z ↦ intervalFullSemigroupOperator a
        (fun w ↦ intervalConjugateKernelOperator b Q w) z) =ᶠ[nhds x]
      (fun z ↦ intervalConjugateKernelOperator (a + b) Q z) := by
  let B : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator b Q z
  let F : ℝ → ℝ := fun z ↦ intervalFullSemigroupOperator a B z
  let J : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator (a + b) Q z
  have hEqOn : Set.EqOn F J (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    dsimp [F, J, B]
    exact intervalFullSemigroupOperator_comp_conjugateKernel
      ha hb hQcont hQint hQbound hz
  have hEqOpen : Set.EqOn F J (Set.Ioo (-1 : ℝ) 2) := by
    intro z hz
    by_cases hz0 : z < 0
    · have hnz : -z ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [hz.1, hz.2]
      calc
        F z = F (-z) := by
          dsimp [F]
          exact (Chemotaxis.intervalFullSemigroupOperator_even_zero a B z).symm
        _ = J (-z) := hEqOn hnz
        _ = J z := by
          dsimp [J]
          exact
            Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_even_zero
              (a + b) Q z
    · by_cases hz1 : z ≤ 1
      · exact hEqOn ⟨le_of_not_gt hz0, hz1⟩
      · have htwoz : 2 - z ∈ Set.Icc (0 : ℝ) 1 := by
          constructor <;> linarith [hz.1, hz.2]
        calc
          F z = F (2 - z) := by
            dsimp [F]
            exact (Chemotaxis.intervalFullSemigroupOperator_even_one a B z).symm
          _ = J (2 - z) := hEqOn htwoz
          _ = J z := by
            dsimp [J]
            exact
              Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_even_one
                (a + b) Q z
  have hxOpen : x ∈ Set.Ioo (-1 : ℝ) 2 := by
    constructor <;> linarith [hx.1, hx.2]
  filter_upwards [isOpen_Ioo.mem_nhds hxOpen] with z hz
  simpa [F, J, B] using hEqOpen hz
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Away from zero lag, the literal Hessian of a fixed conjugate-kernel
slice is jointly continuous in lag and closed physical space. -/
theorem intervalConjugateKernelOperator_secondDeriv_jointContinuousOn_Ioi_Icc
    {Q : ℝ → ℝ} (hQcont : Continuous Q)
    (hQint : Integrable Q (intervalMeasure 1)) {CQ : ℝ}
    (hQbound : ∀ y, |Q y| ≤ CQ) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator q.1 Q z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro q hq
  rcases q with ⟨r, x⟩
  have hr : 0 < r := hq.1
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := hq.2
  let b : ℝ := r / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := by dsimp [b]; linarith
  let B : ℝ → ℝ := fun z ↦ intervalConjugateKernelOperator b Q z
  have hBdiff : Differentiable ℝ B := fun z ↦
    (Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_hasDerivAt
      hb hQint hQbound z).differentiableAt
  have hBcont : Continuous B := hBdiff.continuous
  obtain ⟨MB, hMB⟩ :=
    intervalConjugateKernelOperator_cosineCoeff_bounded hb hQcont
  let G : ℝ × ℝ → ℝ := fun w ↦
    unitIntervalCosineHeatSecondValue (w.1 - b) (cosineCoeffs B) w.2
  have hGAt : ContinuousAt G (r, x) := by
    have hspec :=
      Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatSecondValue_continuousOn_Ioi_prod
        hMB
    have hmem : (r - b, x) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
      ⟨sub_pos.mpr hbr, Set.mem_univ x⟩
    have hspecAt := hspec.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)
    have hmap : ContinuousAt (fun w : ℝ × ℝ ↦ (w.1 - b, w.2)) (r, x) := by
      fun_prop
    have hcomp := ContinuousAt.comp (x := (r, x)) hspecAt hmap
    exact hcomp
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1
  have hagree : ∀ w ∈ S, b < w.1 →
      (fun w : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator w.1 Q z) y) w.2)
      w = G w := by
    intro w hw hbw
    have hlag : 0 < w.1 - b := sub_pos.mpr hbw
    have hev := intervalFullSemigroup_comp_conjugate_eventuallyEq_Icc_of_add
      hlag hb hQcont hQint hQbound hw.2
    calc
      deriv (fun y : ℝ ↦ deriv
          (fun z : ℝ ↦ intervalConjugateKernelOperator w.1 Q z) y) w.2 =
          deriv (fun y : ℝ ↦ deriv
            (fun z : ℝ ↦ intervalFullSemigroupOperator (w.1 - b) B z) y) w.2 := by
        have heqLag : w.1 - b + b = w.1 := by ring
        simpa [B, heqLag] using hev.deriv.deriv_eq.symm
      _ = G w := intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
        hlag hBcont hMB hw.2
  have hb_event : ∀ᶠ w in nhds (r, x), b < w.1 := by
    filter_upwards [prod_mem_nhds (Ioi_mem_nhds hbr) univ_mem] with w hw
    exact hw.1
  have heq :
      (fun w : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator w.1 Q z) y) w.2)
        =ᶠ[nhdsWithin (r, x) S] G := by
    filter_upwards [self_mem_nhdsWithin,
      hb_event.filter_mono nhdsWithin_le_nhds] with w hwS hbw
    exact hagree w hwS hbw
  exact (hGAt.continuousWithinAt.congr_of_eventuallyEq heq
    (hagree (r, x) hq hbr))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A conjugate-kernel Hessian history cut off strictly before the target
time is jointly continuous in target time and interior space. -/
theorem intervalConjugateDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint
    {a t x CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t)
    {Q : ℝ → ℝ → ℝ}
    (hQ_meas : Measurable (Function.uncurry Q))
    (hQ_cont : ∀ s, Continuous (Q s))
    (hQ_int : ∀ s, Integrable (Q s) (intervalMeasure 1))
    (hQ_bound : ∀ s y, |Q s y| ≤ CQ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousWithinAt
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s) (Q s) z) y) q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1)
      (t, x) := by
  let d : ℝ := (t - a) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let c : ℝ := a + d
  have hct : c < t := by dsimp [c, d]; linarith
  let B : ℝ :=
    (5 * Real.sqrt 2 / 2) * (d / 2) ^ (-(1 : ℝ)) *
      (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
        (d / 2) ^ (-(1 / 2) : ℝ) * CQ)
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1
  have hnear0 : Set.Ioi c ×ˢ Set.univ ∈ nhds (t, x) :=
    prod_mem_nhds (Ioi_mem_nhds hct) univ_mem
  have hnear : Set.Ioi c ×ˢ Set.univ ∈ nhdsWithin (t, x) S :=
    Filter.mem_inf_of_left hnear0
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (s := S)
    (bound := fun _ : ℝ ↦ B) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
    have hqc : c < q.1 := hq.1
    have hqa : a < q.1 := by
      dsimp [c] at hqc
      linarith [hd]
    have hq0 : 0 < q.1 := lt_of_le_of_lt ha0 hqa
    have hsecond : ∀ s ∈ Set.Ioo (0 : ℝ) q.1,
        DifferentiableAt ℝ
          (fun z ↦ deriv
            (fun w ↦ intervalConjugateKernelOperator (q.1 - s) (Q s) w) z) q.2 := by
      intro s hs
      exact intervalConjugateKernelOperator_hasDerivAt_deriv_of_split_Icc
        (sub_pos.mpr hs.2) (hQ_cont s) (hQ_int s) (hQ_bound s) hqS.2
    have hm :=
      intervalConjugateKernelOperator_s_dependent_secondDeriv_aestronglyMeasurable_x
        hq0 hQ_meas hQ_int hQ_bound hsecond
    have hsub : Set.uIoc (0 : ℝ) a ⊆ Set.uIoc (0 : ℝ) q.1 := by
      rw [Set.uIoc_of_le ha0, Set.uIoc_of_le hq0.le]
      exact Set.Ioc_subset_Ioc le_rfl hqa.le
    exact hm.mono_measure (Measure.restrict_mono hsub le_rfl)
  · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqS
    filter_upwards with s hs
    rw [Set.uIoc_of_le ha0] at hs
    have hqc : c < q.1 := hq.1
    dsimp [c] at hqc
    have hlag : 0 < q.1 - s := by linarith [hd, hs.2, hqc]
    have hdlag : d ≤ q.1 - s := by linarith [hs.2, hqc]
    have hraw := intervalConjugateKernelOperator_timeDeriv_abs_le_of_lower
      hd hdlag (hQ_cont s) (hQ_int s) (hQ_bound s)
        hqS.2
    rw [(intervalConjugateKernelOperator_hasDerivAt_time_secondDeriv_Icc
      hlag (hQ_cont s) (hQ_int s) (hQ_bound s)
        hqS.2).deriv] at hraw
    simpa [B, Real.norm_eq_abs] using hraw
  · filter_upwards with s hs
    rw [Set.uIoc_of_le ha0] at hs
    have hlag : 0 < t - s := by linarith [hs.2, hat]
    have hbase :=
      intervalConjugateKernelOperator_secondDeriv_jointContinuousOn_Ioi_Icc
        (hQ_cont s) (hQ_int s) (hQ_bound s)
    let L : Set (ℝ × ℝ) := Set.Ioi s ×ˢ Set.Icc (0 : ℝ) 1
    have hcomp : ContinuousOn
        (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
          (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s) (Q s) z) y) q.2)
        L := by
      apply hbase.comp
        (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ (q.1 - s, q.2))).continuousOn
      intro q hq
      have hmapmem : (q.1 - s, q.2) ∈
          Set.Ioi (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) 1 := by
        change 0 < q.1 - s ∧ q.2 ∈ Set.Icc (0 : ℝ) 1
        exact ⟨sub_pos.mpr hq.1, hq.2⟩
      exact hmapmem
    have hst : s < t := hs.2.trans_lt hat
    have hmemL : (t, x) ∈ L := by
      change s < t ∧ x ∈ Set.Icc (0 : ℝ) 1
      exact ⟨hst, hx⟩
    have hopen : Set.Ioi s ×ˢ Set.univ ∈ nhds (t, x) :=
      prod_mem_nhds (Ioi_mem_nhds hst) univ_mem
    have hlocal : L ∈ nhdsWithin (t, x) S := by
      have hinter := Filter.inter_mem (Filter.mem_inf_of_left hopen)
        (self_mem_nhdsWithin (a := (t, x)) (s := S))
      refine Filter.mem_of_superset hinter ?_
      intro q hq
      exact ⟨hq.1.1, hq.2.2⟩
    exact (hcomp.continuousWithinAt hmemL).mono_of_mem_nhdsWithin hlocal
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainChemotaxisDivM intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.IntervalResolverWeakBounds (intervalNeumannResolverGradHolderWeight
  intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
  resolverGradReal_holder_Icc_of_bounded_smallTheta)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the whole physical closed interval, the ordinary derivative of the
actual coupled resolver value agrees with the weak resolver-gradient series.
The interior is the weak continuous-source derivative bridge; at the two
endpoints both sides are zero. -/
theorem conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (coupledChemicalConcentration p D.u t)) x =
      resolverGradReal p (D.u t) x := by
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · subst x
    rw [(conjugateMildM_coupledChemical_closedC2_endpointDerivs
      D hu₀_bound hu₀_meas ht htT).2.1, resolverGradReal_zero]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · subst x
      rw [(conjugateMildM_coupledChemical_closedC2_endpointDerivs
        D hu₀_bound hu₀_meas ht htT).2.2, resolverGradReal_one]
    · have hUcont : ContinuousOn (intervalDomainLift (D.u t))
          (Set.Icc (0 : ℝ) 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1)
            (intervalDomainLift (D.u t)) = D.u t := by
          ext ⟨z, hz⟩
          simp [Set.domRestrict, intervalDomainLift, hz]
        rw [heq]
        exact D.hcont t ht htT
      have hraw :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont ⟨hx0, hx1⟩
      simpa [coupledChemicalConcentration] using hraw.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At every positive-time interior point, the representative is exactly the
ordinary derivative of the actual weak chemotaxis flux. -/
theorem deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (chemFluxMLifted p (D.u t)) x =
      conjugateMildMChemDivJointRep p D.u t x := by
  have hcomponents := conjugateMildM_chemFlux_deriv_eq_components
    D hu₀_bound hu₀_meas ht htT hx
  dsimp only at hcomponents
  rw [hcomponents,
    conjugateMildM_resolverGrad_deriv_eq_physical D ht htT hx]
  have hvx := conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
    D hu₀_bound hu₀_meas ht htT (Set.Ioo_subset_Icc_self hx)
  rw [← hvx]
  simp only [conjugateMildMChemDivJointRep, coupledChemicalConcentration]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The literal physical divergence source agrees on the open spatial
interval with the jointly continuous representative. -/
theorem intervalDomainMChemotaxisDiv_eq_conjugateMildMChemDivJointRep_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainChemotaxisDivM p (D.u t)
        (coupledChemicalConcentration p D.u t)
        ⟨x, Set.Ioo_subset_Icc_self hx⟩ =
      conjugateMildMChemDivJointRep p D.u t x := by
  have heq :
      (fun y : ℝ => intervalDomainLift (D.u t) y ^ p.m *
          deriv (intervalDomainLift
            (coupledChemicalConcentration p D.u t)) y /
          (1 + intervalDomainLift
            (coupledChemicalConcentration p D.u t) y) ^ p.β)
        =ᶠ[𝓝 x] chemFluxMLifted p (D.u t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [conjugateMildM_coupledChemical_deriv_eq_resolverGradReal_Icc
      D hu₀_bound hu₀_meas ht htT (Set.Ioo_subset_Icc_self hy)]
    rfl
  unfold intervalDomainChemotaxisDivM
  rw [heq.deriv_eq]
  exact deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
    D hu₀_bound hu₀_meas ht htT hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On every positive-time late strip, the representative has exactly the
interior spatial Holder control consumed by the generic Duhamel theorem.  No
uniform bound as the lower cutoff tends to zero is asserted. -/
theorem conjugateMildMChemDivJointRep_positiveTime_holder_uniform
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ eta H : ℝ, 0 < eta ∧ eta < 1 ∧ 0 ≤ H ∧
      ∀ t, τ ≤ t → t ≤ D.T →
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
          |conjugateMildMChemDivJointRep p D.u t x -
            conjugateMildMChemDivJointRep p D.u t y| ≤
              H * |x - y| ^ eta := by
  obtain ⟨eta, H, heta0, heta1, hH, hholder⟩ :=
    conjugateMildM_chemFlux_deriv_positiveTime_holder_uniform
      D hu₀_bound hu₀_meas hτ
  refine ⟨eta, H, heta0, heta1, hH, ?_⟩
  intro t hτt htT x hx y hy
  have ht : 0 < t := hτ.trans_le hτt
  rw [← deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
      D hu₀_bound hu₀_meas ht htT hx,
    ← deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
      D hu₀_bound hu₀_meas ht htT hy]
  exact hholder t hτt htT x hx y hy
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainM intervalDomainChemotaxisDivM intervalDomainLaplacian intervalDomainLift
  intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM chemFluxMLifted)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Direct target-time differentiation of all three faithful mild-equation
legs at a positive interior time and spatial point. -/
theorem conjugateMildM_intervalDomainLift_hasDerivAt_time_expanded
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => intervalDomainLift (D.u tau) x)
      (deriv (fun y : ℝ => deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x
        + (-p.χ₀) *
          ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (D.u s)) z) y) x)
            + deriv (chemFluxMLifted p (D.u t)) x)
        + ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalFullSemigroupOperator (t - s)
                (logisticLifted p (D.u s)) z) y) x)
            + logisticLifted p (D.u t) x))
      t := by
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hinit :=
    intervalFullSemigroupOperator_lift_hasDerivAt_time_secondDeriv_Icc
      hu₀_cont ht hxIcc
  have hchem := conjugateMildM_chemDuhamel_hasDerivAt_time
    D hu₀_bound hu₀_meas ht htT hx
  have hlog := conjugateMildM_logisticDuhamel_hasDerivAt_time
    D hu₀_bound hu₀_meas ht htT hxIcc
  let rhs : ℝ → ℝ := fun tau =>
    intervalFullSemigroupOperator tau (intervalDomainLift u₀) x
      + (-p.χ₀) * (∫ s in (0 : ℝ)..tau,
          intervalConjugateKernelOperator (tau - s)
            (chemFluxMLifted p (D.u s)) x)
      + ∫ s in (0 : ℝ)..tau,
          intervalFullSemigroupOperator (tau - s)
            (logisticLifted p (D.u s)) x
  have hrhs : HasDerivAt rhs
      (deriv (fun y : ℝ => deriv
          (fun z : ℝ =>
            intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x
        + (-p.χ₀) *
          ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (D.u s)) z) y) x)
            + deriv (chemFluxMLifted p (D.u t)) x)
        + ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
              (fun z : ℝ => intervalFullSemigroupOperator (t - s)
                (logisticLifted p (D.u s)) z) y) x)
            + logisticLifted p (D.u t) x)) t := by
    dsimp [rhs]
    exact (hinit.add (hchem.const_mul (-p.χ₀))).add hlog
  have hev :
      (fun tau : ℝ => intervalDomainLift (D.u tau) x) =ᶠ[nhds t] rhs := by
    filter_upwards [Ioo_mem_nhds ht htT] with tau htau
    have hm := D.hmild tau htau.1 htau.2.le ⟨x, hxIcc⟩
    simpa [rhs, intervalDomainLift, hxIcc, intervalConjugateDuhamelMapM] using hm
  exact hev.hasDerivAt_iff.mpr hrhs
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful mild solution satisfies the literal parabolic `u` equation
at every positive interior space-time point. -/
theorem conjugateMildM_intervalDomainLift_hasDerivAt_time_pde
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => intervalDomainLift (D.u tau) x)
      (intervalDomainLaplacian (D.u t)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩
        - p.χ₀ * intervalDomainChemotaxisDivM p (D.u t)
          (coupledChemicalConcentration p D.u t)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩
        + D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
          (p.a - p.b * (D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ p.α))
      t := by
  have htime := conjugateMildM_intervalDomainLift_hasDerivAt_time_expanded
    D hu₀_cont hu₀_bound hu₀_meas ht htT hx
  let I₂ : ℝ := deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalFullSemigroupOperator t
      (intervalDomainLift u₀) z) y) x
  let Iker : ℝ := ∫ z, deriv (fun y : ℝ => deriv
    (fun w : ℝ => intervalNeumannFullKernel t w z) y) x *
      intervalDomainLift u₀ z ∂(intervalMeasure 1)
  let C₂ : ℝ := ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) y) x
  let R₂ : ℝ := ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
    (fun z : ℝ => intervalFullSemigroupOperator (t - s)
      (logisticLifted p (D.u s)) z) y) x
  let Qx : ℝ := deriv (chemFluxMLifted p (D.u t)) x
  let Lx : ℝ := logisticLifted p (D.u t) x
  let U₂ : ℝ := deriv
    (fun y : ℝ => deriv (intervalDomainLift (D.u t)) y) x
  change HasDerivAt _ (I₂ + (-p.χ₀) * (C₂ + Qx) + (R₂ + Lx)) t at htime
  have hinit₂ :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
      ht hu₀_meas hu₀_bound x
  have hI₂ : I₂ = Iker := by
    simpa [I₂, Iker] using hinit₂.deriv
  have hspace := conjugateMildM_intervalDomainLift_deriv_hasDerivAt_interior
    D hu₀_bound hu₀_meas ht htT.le hx
  have hU₂ : U₂ = Iker + (-p.χ₀) * C₂ + R₂ := by
    simpa [U₂, Iker, C₂, R₂] using hspace.deriv
  have hQx : Qx = intervalDomainChemotaxisDivM p (D.u t)
      (coupledChemicalConcentration p D.u t)
      ⟨x, Set.Ioo_subset_Icc_self hx⟩ := by
    dsimp [Qx]
    calc
      deriv (chemFluxMLifted p (D.u t)) x =
          conjugateMildMChemDivJointRep p D.u t x :=
        deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas ht htT.le hx
      _ = intervalDomainChemotaxisDivM p (D.u t)
          (coupledChemicalConcentration p D.u t)
          ⟨x, Set.Ioo_subset_Icc_self hx⟩ :=
        (intervalDomainMChemotaxisDiv_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas ht htT.le hx).symm
  have hLx : Lx = D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
      (p.a - p.b * (D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ p.α) := by
    simp [Lx, logisticLifted, intervalLogisticSource,
      intervalDomainLift, Set.Ioo_subset_Icc_self hx]
  have hUlap : U₂ = intervalDomainLaplacian (D.u t)
      ⟨x, Set.Ioo_subset_Icc_self hx⟩ := by
    rfl
  have hcoef :
      I₂ + (-p.χ₀) * (C₂ + Qx) + (R₂ + Lx) =
        intervalDomainLaplacian (D.u t)
            ⟨x, Set.Ioo_subset_Icc_self hx⟩
          - p.χ₀ * intervalDomainChemotaxisDivM p (D.u t)
            (coupledChemicalConcentration p D.u t)
            ⟨x, Set.Ioo_subset_Icc_self hx⟩
          + D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ *
            (p.a - p.b *
              (D.u t ⟨x, Set.Ioo_subset_Icc_self hx⟩) ^ p.α) := by
    rw [hI₂]
    calc
      Iker + (-p.χ₀) * (C₂ + Qx) + (R₂ + Lx) =
          (Iker + (-p.χ₀) * C₂ + R₂) +
            (-p.χ₀) * Qx + Lx := by ring
      _ = U₂ + (-p.χ₀) * Qx + Lx := by rw [← hU₂]
      _ = _ := by rw [hUlap, hQx, hLx]; ring
  exact htime.congr_deriv hcoef
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise derivative form of the literal `u` equation on the subtype
domain. -/
theorem conjugateMildM_timeDeriv_eq_pde_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t < D.T)
    {X : intervalDomainPoint} (hX : X.1 ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun tau : ℝ => D.u tau X) t =
      intervalDomainLaplacian (D.u t) X
        - p.χ₀ * intervalDomainChemotaxisDivM p (D.u t)
          (coupledChemicalConcentration p D.u t) X
        + D.u t X * (p.a - p.b * (D.u t X) ^ p.α) := by
  have hmain := conjugateMildM_intervalDomainLift_hasDerivAt_time_pde
    D hu₀_cont hu₀_bound hu₀_meas ht htT hX
  have hfun : (fun tau : ℝ => D.u tau X) =
      fun tau : ℝ => intervalDomainLift (D.u tau) X.1 := by
    funext tau
    simp [intervalDomainLift]
  rw [hfun]
  simpa using hmain.deriv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- `BoundedDomainData.timeDeriv` form consumed by the classical-solution
assembly. -/
theorem conjugateMildM_intervalDomainM_pde_u
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t < D.T)
    {X : intervalDomainPoint} (hX : X ∈ intervalDomainM.inside) :
    intervalDomainM.timeDeriv D.u t X =
      intervalDomainM.laplacian (D.u t) X
        - p.χ₀ * intervalDomainM.chemotaxisDiv p (D.u t)
          (coupledChemicalConcentration p D.u t) X
        + D.u t X * (p.a - p.b * (D.u t X) ^ p.α) := by
  change deriv (fun tau : ℝ => D.u tau X) t = _
  exact conjugateMildM_timeDeriv_eq_pde_interior
    D hu₀_cont hu₀_bound hu₀_meas ht htT hX
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM chemFluxMLifted)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Direct target-time differentiation of all three faithful mild-equation
legs at every point of the closed physical interval. -/
theorem conjugateMildM_intervalDomainLift_hasDerivAt_time_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ ↦ intervalDomainLift (D.u tau) x)
      (conjugateMildMTimeDerivJointRep D t x) t := by
  have hinit :=
    intervalFullSemigroupOperator_lift_hasDerivAt_time_secondDeriv_Icc
      hu₀_cont ht hx
  have hchem := conjugateMildM_chemDuhamel_hasDerivAt_time_Icc
    D hu₀_bound hu₀_meas ht htT hx
  have hlog := conjugateMildM_logisticDuhamel_hasDerivAt_time
    D hu₀_bound hu₀_meas ht htT hx
  let rhs : ℝ → ℝ := fun tau ↦
    intervalFullSemigroupOperator tau (intervalDomainLift u₀) x
      + (-p.χ₀) * (∫ s in (0 : ℝ)..tau,
          intervalConjugateKernelOperator (tau - s)
            (chemFluxMLifted p (D.u s)) x)
      + ∫ s in (0 : ℝ)..tau,
          intervalFullSemigroupOperator (tau - s)
            (logisticLifted p (D.u s)) x
  have hrhs : HasDerivAt rhs (conjugateMildMTimeDerivJointRep D t x) t := by
    dsimp [rhs, conjugateMildMTimeDerivJointRep]
    exact (hinit.add (hchem.const_mul (-p.χ₀))).add hlog
  have hev :
      (fun tau : ℝ ↦ intervalDomainLift (D.u tau) x) =ᶠ[nhds t] rhs := by
    filter_upwards [Ioo_mem_nhds ht htT] with tau htau
    have hm := D.hmild tau htau.1 htau.2.le ⟨x, hx⟩
    simpa [rhs, intervalDomainLift, hx, intervalConjugateDuhamelMapM] using hm
  exact hev.hasDerivAt_iff.mpr hrhs
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (constExtend_eq_lift_on_Icc intervalDomainConstExtend intervalDomainLift intervalDomainPoint
  intervalMeasure semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_continuous_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 def jointChemFluxBoundConst_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) : ℝ :=
  D.M ^ p.m * (Real.sqrt (∑' k : ℕ,
    (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
      (2 * (p.ν * D.M ^ p.γ)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxBoundConst_nonneg_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    0 ≤ _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b D := by
  unfold _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b
  exact mul_nonneg (Real.rpow_nonneg D.hM.le _)
    (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg D.hM.le _))))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_measurable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    Measurable (Function.uncurry (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D)) := by
  have hbase := chemFluxMLifted_uncurry_measurable
    (p := p) (u := D.u) D.hmeas
  unfold _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b
  refine Measurable.ite ?_ hbase measurable_const
  exact ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
    ((isClosed_Iic.preimage continuous_fst).measurableSet)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_bound_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s y, |_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s y| ≤ _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b D := by
  intro s y
  unfold _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b
  split_ifs with hs
  · exact chemFluxMLifted_abs_le_of_pos_slice p D.hc D.floor_le_bound
      (D.hbound s hs.1 hs.2) (D.hfloor s hs.1 hs.2)
        (D.hcont s hs.1 hs.2) y
  · simpa using _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_nonneg_from_bdcf17761b D
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_continuous_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Continuous (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s) := by
  intro s
  unfold _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b
  split_ifs with hs
  · exact chemFluxMLifted_continuous_of_pos_slice p D.hc D.floor_le_bound
      (D.hbound s hs.1 hs.2) (D.hfloor s hs.1 hs.2)
        (D.hcont s hs.1 hs.2)
  · exact continuous_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemFluxWindowCutoff_integrable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Integrable (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s) (intervalMeasure 1) := by
  intro s
  simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
  exact (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_continuous_from_bdcf17761b D s).continuousOn.integrableOn_Icc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointConstExtend_eq_apply_unitClip_from_bdcf17761b
    (f : intervalDomainPoint → ℝ) (y : ℝ) :
    intervalDomainConstExtend f y = f (unitClip y) := by
  unfold intervalDomainConstExtend unitClip
  by_cases h0 : y ≤ 0
  · simp only [dif_pos h0]
    congr 1
    apply Subtype.ext
    simp [min_eq_left (h0.trans zero_le_one), max_eq_left h0]
  · simp only [dif_neg h0]
    by_cases h1 : 1 ≤ y
    · simp only [dif_pos h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_right h1]
    · simp only [dif_neg h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_left (le_of_not_ge h1), max_eq_right (le_of_not_ge h0)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_measurable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    Measurable (Function.uncurry (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a)) := by
  let A : Set (ℝ × ℝ) := {q | a < q.1 ∧ q.1 < D.T}
  let R : ℝ × ℝ → ℝ := fun q =>
    conjugateMildMChemDivJointRep p D.u q.1 (unitClip q.2).1
  have hmap : Continuous
      (fun q : ℝ × ℝ => (q.1, (unitClip q.2).1)) :=
    continuous_fst.prodMk
      (continuous_subtype_val.comp (unitClip_continuous.comp continuous_snd))
  have hR : ContinuousOn R A := by
    apply (conjugateMildMChemDivJointRep_jointContinuousOn
      D hu₀_bound hu₀_meas).comp hmap.continuousOn
    intro q hq
    exact Set.mem_prod.mpr
      ⟨⟨ha.trans_lt hq.1, hq.2⟩, (unitClip q.2).2⟩
  have hA : MeasurableSet A :=
    ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
      ((isOpen_Iio.preimage continuous_fst).measurableSet)
  have hpiece : Function.uncurry (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a) =
      A.piecewise R (fun _ => 0) := by
    funext q
    by_cases hq : q ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hq]
      have hq' : a < q.1 ∧ q.1 < D.T := by simpa [A] using hq
      change (if a < q.1 ∧ q.1 < D.T then
          intervalDomainConstExtend
            (fun x : intervalDomainPoint =>
              conjugateMildMChemDivJointRep p D.u q.1 x.1) q.2 else 0) = _
      rw [if_pos hq', _root_.Chemotaxis.Paper2.jointConstExtend_eq_apply_unitClip_from_bdcf17761b]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hq]
      have hq' : ¬ (a < q.1 ∧ q.1 < D.T) := by simpa [A] using hq
      change (if a < q.1 ∧ q.1 < D.T then
          intervalDomainConstExtend
            (fun x : intervalDomainPoint =>
              conjugateMildMChemDivJointRep p D.u q.1 x.1) q.2 else 0) = 0
      rw [if_neg hq']
  rw [hpiece]
  exact ContinuousOn.measurable_piecewise hR continuousOn_const hA
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_continuous_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ s, Continuous (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s) := by
  intro s
  by_cases hs : a < s ∧ s < D.T
  · rw [show _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s =
        intervalDomainConstExtend
          (fun x : intervalDomainPoint =>
            conjugateMildMChemDivJointRep p D.u s x.1) by
      funext y
      simp [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, hs]]
    apply Chemotaxis.IntervalDomain.constExtend_continuous
    have hslice : ContinuousOn
        (fun x : intervalDomainPoint =>
          conjugateMildMChemDivJointRep p D.u s x.1) Set.univ := by
      apply (conjugateMildMChemDivJointRep_jointContinuousOn
        D hu₀_bound hu₀_meas).comp
        (continuous_const.prodMk continuous_subtype_val).continuousOn
      intro x _hx
      exact Set.mem_prod.mpr ⟨⟨ha.trans_lt hs.1, hs.2⟩, x.2⟩
    simpa only [continuousOn_univ] using hslice
  · rw [show _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s = fun _ : ℝ => 0 by
      funext y
      simp [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, hs]]
    exact continuous_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_integrable_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ s, Integrable (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s) (intervalMeasure 1) := by
  intro s
  simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
  exact (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_continuous_from_bdcf17761b
    D hu₀_bound hu₀_meas ha s).continuousOn.integrableOn_Icc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_bounded_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s y, |_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s y| ≤ C := by
  obtain ⟨C, hC, hraw⟩ :=
    conjugateMildM_chemFlux_deriv_positiveTime_uniformBound
      D hu₀_bound hu₀_meas ha
  refine ⟨C, hC, ?_⟩
  intro s y
  by_cases hs : a < s ∧ s < D.T
  · rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_pos hs,
      _root_.Chemotaxis.Paper2.jointConstExtend_eq_apply_unitClip_from_bdcf17761b]
    let R : ℝ → ℝ := conjugateMildMChemDivJointRep p D.u s
    have hRcont : ContinuousOn R (Set.Icc (0 : ℝ) 1) := by
      apply (conjugateMildMChemDivJointRep_jointContinuousOn
        D hu₀_bound hu₀_meas).comp
        (continuous_const.prodMk continuous_id).continuousOn
      intro z hz
      exact Set.mem_prod.mpr ⟨⟨ha.trans hs.1, hs.2⟩, hz⟩
    have hRIoo : ∀ z ∈ Set.Ioo (0 : ℝ) 1, |R z| ≤ C := by
      intro z hz
      rw [show R z = deriv (chemFluxMLifted p (D.u s)) z by
        symm
        exact deriv_chemFluxMLifted_eq_conjugateMildMChemDivJointRep_interior
          D hu₀_bound hu₀_meas (ha.trans hs.1) hs.2.le hz]
      exact hraw s hs.1.le hs.2.le z hz
    have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
      closure_Ioo (by norm_num)
    have hzcl : (unitClip y).1 ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [hcl]
      exact (unitClip y).2
    exact le_on_closure (s := Set.Ioo (0 : ℝ) 1)
      (f := fun z => |R z|) (g := fun _ => C) hRIoo
      (by simpa [hcl] using hRcont.abs) continuousOn_const hzcl
  · rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_neg hs, abs_zero]
    exact hC
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem jointChemDivLateConstCutoff_positiveStripHolder_from_bdcf17761b
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    (a : ℝ) :
    ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ D.T →
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
            |_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s x -
              _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s y| ≤
                HQ * |x - y| ^ theta := by
  intro tau htau
  obtain ⟨theta, HQ, htheta0, htheta1, hHQ, hraw⟩ :=
    conjugateMildMChemDivJointRep_positiveTime_holder_uniform
      D hu₀_bound hu₀_meas htau
  refine ⟨theta, HQ, htheta0, htheta1, hHQ, ?_⟩
  intro s htaus hsT x hx y hy
  by_cases hs : a < s ∧ s < D.T
  · have hLx : _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s x =
        conjugateMildMChemDivJointRep p D.u s x := by
      rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_pos hs,
        constExtend_eq_lift_on_Icc (Set.Ioo_subset_Icc_self hx)]
      simp [intervalDomainLift, Set.Ioo_subset_Icc_self hx]
    have hLy : _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s y =
        conjugateMildMChemDivJointRep p D.u s y := by
      rw [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_pos hs,
        constExtend_eq_lift_on_Icc (Set.Ioo_subset_Icc_self hy)]
      simp [intervalDomainLift, Set.Ioo_subset_Icc_self hy]
    rw [hLx, hLy]
    exact hraw s htaus hsT x hx y hy
  · simp only [_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b, if_neg hs, sub_self, abs_zero]
    exact mul_nonneg hHQ (Real.rpow_nonneg (abs_nonneg _) _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity of the actual chemotaxis Hessian on any strip whose
lower endpoint is strictly positive. -/
 theorem conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn_after
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a : ℝ} (ha : 0 < a) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s)
          (chemFluxMLifted p (D.u s)) z) y) q.2)
      (Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let Qc : ℝ → ℝ → ℝ := _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D
  let L : ℝ → ℝ → ℝ := _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a
  let S : Set (ℝ × ℝ) := Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1
  have hQc_meas : Measurable (Function.uncurry Qc) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_measurable_from_bdcf17761b D
  have hQc_cont : ∀ s, Continuous (Qc s) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_continuous_from_bdcf17761b D
  have hQc_int : ∀ s, Integrable (Qc s) (intervalMeasure 1) := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_integrable_from_bdcf17761b D
  have hQc_bound : ∀ s y, |Qc s y| ≤ _root_.Chemotaxis.Paper2.jointChemFluxBoundConst_from_bdcf17761b D := by
    simpa [Qc] using _root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_bound_from_bdcf17761b D
  have hOldCont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s) (Qc s) z) y) q.2)
      S := by
    intro q hq
    have hbase :=
      intervalConjugateDuhamel_fixedHistory_secondDeriv_continuousWithinAt_joint
        ha.le hq.1.1 hQc_meas hQc_cont hQc_int hQc_bound hq.2
    exact hbase.mono (by
      intro z hz
      exact Set.mem_prod.mpr ⟨ha.trans hz.1.1, hz.2⟩)
  obtain ⟨CL, hCL, hLbound⟩ :=
    _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_bounded_from_bdcf17761b D hu₀_bound hu₀_meas ha
  have hLmeas : Measurable (Function.uncurry L) := by
    simpa [L] using _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_measurable_from_bdcf17761b
      D hu₀_bound hu₀_meas ha.le
  have hLcont : ∀ s, Continuous (L s) := by
    simpa [L] using _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_continuous_from_bdcf17761b
      D hu₀_bound hu₀_meas ha.le
  have hLint : ∀ s, Integrable (L s) (intervalMeasure 1) := by
    simpa [L] using _root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_integrable_from_bdcf17761b
      D hu₀_bound hu₀_meas ha.le
  have hLholder : ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ D.T →
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
            |L s x - L s y| ≤ HQ * |x - y| ^ theta := by
    simpa [L] using
      (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_positiveStripHolder_from_bdcf17761b
        D hu₀_bound hu₀_meas a)
  have hLateBase :=
    intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
      D.hT hLmeas hLcont hLint hLbound hLholder
  have hLateCont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (L s) z) y) q.2)
      S :=
    hLateBase.mono (by
      intro q hq
      exact Set.mem_prod.mpr ⟨⟨ha.trans hq.1.1, hq.1.2⟩, hq.2⟩)
  have hsum := hOldCont.add hLateCont
  refine hsum.congr ?_
  intro q hq
  simpa [Qc, L, S] using
    (conjugateMildM_chemHessian_decomposition_after
      D hu₀_bound hu₀_meas ha hq.1.1 hq.1.2 hq.2).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Hessian history of the faithful chemotaxis Duhamel leg is jointly
continuous at strict positive times, including both physical endpoints. -/
theorem conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (q.1 - s)
          (chemFluxMLifted p (D.u s)) z) y) q.2)
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1
  intro q hq
  let a : ℝ := q.1 / 2
  have ha : 0 < a := by dsimp [a]; linarith [hq.1.1]
  have haq : a < q.1 := by dsimp [a]; linarith [hq.1.1]
  have hstrip := conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn_after
    D hu₀_bound hu₀_meas ha
  have hqstrip : q ∈ Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.mem_prod.mpr ⟨⟨haq, hq.1.2⟩, hq.2⟩
  have hwithin := hstrip q hqstrip
  have hnear0 : Set.Ioi a ×ˢ Set.univ ∈ nhds q :=
    prod_mem_nhds (Ioi_mem_nhds haq) univ_mem
  have hlocal : Set.Ioo a D.T ×ˢ Set.Icc (0 : ℝ) 1 ∈
      nhdsWithin q S := by
    have hinter := Filter.inter_mem (Filter.mem_inf_of_left hnear0)
      (self_mem_nhdsWithin (a := q) (s := S))
    refine Filter.mem_of_superset hinter ?_
    intro z hz
    exact Set.mem_prod.mpr ⟨⟨hz.1.1, hz.2.1.2⟩, hz.2.2⟩
  exact hwithin.mono_of_mem_nhdsWithin hlocal
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Hessian history of the faithful logistic Duhamel leg is jointly
continuous at strict positive times, including both physical endpoints. -/
theorem conjugateMildM_logisticDuhamel_secondDeriv_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s)
          (logisticLifted p (D.u s)) z) y) q.2)
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let F : ℝ → ℝ → ℝ := conjugateMildMLogisticConstCutoff D
  let CL : ℝ := D.M * (p.a + p.b * D.M ^ p.α)
  have hF_meas : Measurable (Function.uncurry F) := by
    simpa [F] using conjugateMildMLogisticConstCutoff_measurable D
  have hF_cont : ∀ s, Continuous (F s) := by
    simpa [F] using conjugateMildMLogisticConstCutoff_continuous D
  have hF_int : ∀ s, Integrable (F s) (intervalMeasure 1) := by
    simpa [F] using conjugateMildMLogisticConstCutoff_integrable D
  have hF_bound : ∀ s y, |F s y| ≤ CL := by
    simpa [F, CL] using conjugateMildMLogisticConstCutoff_bound D
  have hF_holder : ∀ tau, 0 < tau →
      ∃ theta HQ : ℝ, 0 < theta ∧ theta < 1 ∧ 0 ≤ HQ ∧
        ∀ s, tau ≤ s → s ≤ D.T →
          ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
            |F s x - F s y| ≤ HQ * |x - y| ^ theta := by
    intro tau htau
    obtain ⟨HQ, hHQ, hraw⟩ :=
      conjugateMildM_logisticLifted_positiveTime_holder_uniform
        D hu₀_bound hu₀_meas htau
    refine ⟨(1 / 4 : ℝ), HQ, by norm_num, by norm_num, hHQ, ?_⟩
    intro s htaus hsT x hx y hy
    have hs0 : 0 < s := htau.trans_le htaus
    have hxIcc := Set.Ioo_subset_Icc_self hx
    have hyIcc := Set.Ioo_subset_Icc_self hy
    have hFx : F s x = logisticLifted p (D.u s) x := by
      dsimp [F, conjugateMildMLogisticConstCutoff]
      rw [if_pos ⟨hs0, hsT⟩, constExtend_eq_lift_on_Icc hxIcc]
      rfl
    have hFy : F s y = logisticLifted p (D.u s) y := by
      dsimp [F, conjugateMildMLogisticConstCutoff]
      rw [if_pos ⟨hs0, hsT⟩, constExtend_eq_lift_on_Icc hyIcc]
      rfl
    rw [hFx, hFy]
    exact hraw s htaus hsT x hx y hy
  have hbase :=
    intervalFullDuhamel_secondDeriv_jointContinuousOn_of_positiveStripHolder
      D.hT hF_meas hF_cont hF_int hF_bound hF_holder
  refine hbase.congr ?_
  intro q hq
  apply intervalIntegral.integral_congr_ae
  rw [Set.uIoc_of_le hq.1.1.le]
  filter_upwards with s hs
  have hsT : s ≤ D.T := hs.2.trans hq.1.2.le
  have hspace :
      (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s) (F s) z) =
      (fun z : ℝ ↦ intervalFullSemigroupOperator (q.1 - s)
        (logisticLifted p (D.u s)) z) := by
    funext z
    have hFs : F s =
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) := by
      funext y
      dsimp [F, conjugateMildMLogisticConstCutoff]
      rw [if_pos ⟨hs.1, hsT⟩]
    rw [hFs]
    exact semigroupOperator_constExtend_eq_lift
  rw [hspace]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful positive-time derivative representative is jointly
continuous in time and closed physical space.  Its construction uses only
the mild-solution data and the original datum's continuity, bound, and
measurability. -/
theorem conjugateMildMTimeDerivJointRep_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry (conjugateMildMTimeDerivJointRep D))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) :=
    Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1
  have hinit : ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator q.1
          (intervalDomainLift u₀) z) y) q.2) S := by
    apply (intervalFullSemigroupOperator_lift_secondDeriv_jointContinuousOn_Ioi_Icc
      hu₀_cont).mono
    intro q hq
    exact Set.mem_prod.mpr ⟨hq.1.1, hq.2⟩
  have hchemH :=
    conjugateMildM_chemDuhamel_secondDeriv_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hchemTrace :=
    conjugateMildMChemDivJointRep_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hlogH :=
    conjugateMildM_logisticDuhamel_secondDeriv_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hlogTrace :=
    conjugateMildM_logisticLifted_jointContinuousOn
      D hu₀_bound hu₀_meas
  have hchi : ContinuousOn (fun _ : ℝ × ℝ ↦ (-p.χ₀)) S :=
    continuousOn_const
  have hsum :=
    (hinit.add (hchi.mul (hchemH.add hchemTrace))).add
      (hlogH.add hlogTrace)
  exact hsum
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalCoupledRegularityBootstrap
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The direct general-m mild derivative and its closed-space continuity form
the exact resolver-time datum needed by the elliptic series argument. -/
theorem conjugateMildM_resolverTimeFromJointUTData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ResolverTimeFromJointUTData D.T D.u
      (conjugateMildMTimeDerivJointRep D) := by
  refine
    { jointValue := conjugateMildM_jointValue_u D hu₀_bound hu₀_meas
      jointTimeDeriv :=
        conjugateMildMTimeDerivJointRep_jointContinuousOn
          D hu₀_cont hu₀_bound hu₀_meas
      positive := ?_
      hasTimeDeriv := ?_ }
  · intro t ht x hx
    simp only [intervalDomainLift, hx, dif_pos]
    exact D.hc.trans_le (D.hfloor t ht.1 ht.2.le ⟨x, hx⟩)
  · intro t ht x hx
    exact conjugateMildM_intervalDomainLift_hasDerivAt_time_Icc
      D hu₀_cont hu₀_bound hu₀_meas ht.1 ht.2 hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Assemble all seven classical-regularity atoms for the faithful general-m
mild solution. -/
theorem conjugateMildM_classicalRegularityAtoms
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    IntervalClassicalRegularityAtoms D.T D.u
      (coupledChemicalConcentration p D.u) := by
  let H := conjugateMildM_resolverTimeFromJointUTData
    D hu₀_cont hu₀_bound hu₀_meas
  have hvTime := H.coupledChemical_timeRegularity (p := p)
  refine
    { interiorC2 := conjugateMildM_coupled_interiorC2 D hu₀_bound hu₀_meas
      timeC1 := ?_
      jointTimeDeriv :=
        ⟨H.u_timeDeriv_jointContinuousOn_interior, hvTime.2.1⟩
      neumannLimits :=
        conjugateMildM_coupled_neumannLimits D hu₀_bound hu₀_meas
      closedC2 := conjugateMildM_coupled_closedC2 D hu₀_bound hu₀_meas
      closedJointTimeDeriv :=
        ⟨H.u_timeDeriv_jointContinuousOn_closed, hvTime.2.2⟩
      jointValue := conjugateMildM_coupled_jointValue D hu₀_bound hu₀_meas }
  intro X t ht
  have huTime := H.u_timeSlices X
  have hvTimeX := hvTime.1 X
  exact ⟨⟨huTime.1 t ht, hvTimeX.1 t ht⟩, ⟨huTime.2, hvTimeX.2⟩⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful positive-strip mild fixed point is a classical solution of
the published general-m parabolic-elliptic system. -/
theorem conjugateMildM_isPaper2ClassicalSolution
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_cont : Continuous u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    IsPaper2ClassicalSolution intervalDomainM p D.T D.u
      (coupledChemicalConcentration p D.u) := by
  let A := conjugateMildM_classicalRegularityAtoms
    D hu₀_cont hu₀_bound hu₀_meas
  have hpos : ∀ t x, 0 < t → t < D.T → 0 < D.u t x := by
    intro t x ht htT
    exact D.hc.trans_le (D.hfloor t ht htT.le x)
  refine IsPaper2ClassicalSolution.of_components D.hT
    (intervalDomainClassicalRegularity_of_atoms A) hpos ?_ ?_ ?_ ?_
  · intro t x ht htT
    exact coupledChemical_nonneg p
      (fun s hs hsT y ↦ (hpos s y hs hsT).le)
      (fun s hs hsT ↦ D.hcont s hs hsT.le) ht htT x
  · intro t x ht htT hx
    exact conjugateMildM_intervalDomainM_pde_u
      D hu₀_cont hu₀_bound hu₀_meas ht htT hx
  · intro t x ht htT hx
    exact coupledChemical_ellipticPDE_of_closedC2_neumann p hpos
      (fun s hs hsT ↦ (A.closedC2 s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.2)
      t x ht htT hx
  · intro t x ht htT hx
    exact coupledChemical_neumannBC_of_closedC2_neumann p hpos
      (fun s hs hsT ↦ (A.closedC2 s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.1)
      (fun s hs hsT ↦ (A.neumannLimits s ⟨hs, hsT⟩).1.2)
      t x ht htT hx
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM conjugateMildSolutionDataM_exists_paperPositive
  positiveFloorPicardDataM_exists_uniform conjugateMildSolutionDataM_of_picardData)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The datum bound stored by the faithful positive-strip fixed point extends
to its zero extension on the real line. -/
theorem ConjugateMildSolutionDataM.lift_datum_bound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ y, |intervalDomainLift u₀ y| ≤ D.M := by
  intro y
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · simpa [intervalDomainLift, hy] using D.datum_bound ⟨y, hy⟩
  · simp [intervalDomainLift, hy, D.hM.le]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every faithful general-m mild datum produces its concrete classical
solution and initial trace. -/
theorem intervalDomainM_classicalSolution_of_mildData
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (hu₀_cont : Continuous u₀)
    (D : ConjugateMildSolutionDataM p u₀) :
    IsPaper2ClassicalSolution intervalDomainM p D.T D.u
        (Chemotaxis.IntervalCoupledRegularityBootstrap.coupledChemicalConcentration p D.u) ∧
      InitialTrace intervalDomainM u₀ D.u := by
  have hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1) :=
    Chemotaxis.IntervalDuhamelIntegrability.intervalDomainLift_aestronglyMeasurable_of_continuous
      hu₀_cont
  exact ⟨conjugateMildM_isPaper2ClassicalSolution
      D hu₀_cont
        (Chemotaxis.Paper2.ConjugateMildSolutionDataM.lift_datum_bound D) hu₀_meas,
    conjugateMildSolutionDataM_initialTrace p hu₀_cont D⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Faithful local classical existence on `intervalDomainM` for arbitrary
paper-positive data and all positive exponents. -/
theorem intervalDomainM_localExistence_paperPositive_allExponents
    (p : CM2Params) :
    ∀ u₀ : intervalDomainPoint → ℝ,
      PaperPositiveInitialDatum intervalDomainM u₀ →
        ∃ T > 0, ∃ u v : ℝ → intervalDomainPoint → ℝ,
          IsPaper2ClassicalSolution intervalDomainM p T u v ∧
          InitialTrace intervalDomainM u₀ u := by
  intro u₀ hu₀
  let D := (conjugateMildSolutionDataM_exists_paperPositive p hu₀).some
  have H := intervalDomainM_classicalSolution_of_mildData p hu₀.admissible.2 D
  exact ⟨D.T, D.hT, D.u,
    Chemotaxis.IntervalCoupledRegularityBootstrap.coupledChemicalConcentration p D.u,
    H⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The same local construction has a lifespan depending only on a prescribed
positive strip.  This is the form needed by continuation. -/
theorem intervalDomainM_thresholdLocalExistence_positiveStrip_allExponents
    (p : CM2Params) :
    ∀ M c : ℝ, 0 < M → 0 < c → ∃ δ : ℝ, 0 < δ ∧
      ∀ w : intervalDomainPoint → ℝ,
        Continuous w →
        (∀ x, |w x| ≤ M) →
        (∀ x, c ≤ w x) →
        ∃ u v,
          IsPaper2ClassicalSolution intervalDomainM p δ u v ∧
          InitialTrace intervalDomainM w u := by
  intro M c hM hc
  obtain ⟨δ, hδ, hfactory⟩ :=
    positiveFloorPicardDataM_exists_uniform p M c hc
  refine ⟨δ, hδ, ?_⟩
  intro w hw hbound hfloor
  obtain ⟨P, hPT⟩ := hfactory w hw hbound hfloor
  let D := conjugateMildSolutionDataM_of_picardData hw P
  have H := intervalDomainM_classicalSolution_of_mildData p hw D
  have hDT : D.T = δ := by
    change P.T = δ
    exact hPT
  subst δ
  exact ⟨D.u,
    Chemotaxis.IntervalCoupledRegularityBootstrap.coupledChemicalConcentration p D.u,
    H⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Autonomy of the faithful general-`m` equation under a positive time
shift. -/
theorem classicalSolution_timeShiftM
    {p : CM2Params} {T τ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ0 : 0 < τ) (hτT : τ < T) :
    IsPaper2ClassicalSolution intervalDomainM p (T - τ)
      (fun t x => u (t + τ) x) (fun t x => v (t + τ) x) := by
  obtain ⟨_, hreg, hposu, hposv, hpdeu, hpdev, hneu⟩ := hsol
  refine IsPaper2ClassicalSolution.of_components (by linarith)
    (Chemotaxis.Paper2.TimeShift.regularityTimeShiftWorks hreg hτ0 hτT)
    ?_ ?_ ?_ ?_ ?_
  · intro t x ht0 htT
    exact hposu (t + τ) x (by linarith) (by linarith)
  · intro t x ht0 htT
    exact hposv (t + τ) x (by linarith) (by linarith)
  · intro t x ht0 htT hx
    have hpde := hpdeu (t + τ) x (by linarith) (by linarith) hx
    simp only [intervalDomainM] at hpde ⊢
    change deriv (fun s => u (s + τ) x) t = _
    rw [deriv_comp_add_const (f := fun s => u s x) (a := τ) t]
    exact hpde
  · intro t x ht0 htT hx
    exact hpdev (t + τ) x (by linarith) (by linarith) hx
  · intro t x ht0 htT hx
    exact hneu (t + τ) x (by linarith) (by linarith) hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every positive-time slice of a faithful solution is a paper-positive
datum. -/
theorem classicalSolution_slice_paperPositiveInitialDatumM
    {p : CM2Params} {T τ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    PaperPositiveInitialDatum intervalDomainM (u τ) := by
  have hcontOn :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol hτ
  have hcont : Continuous (u τ) := by
    have hcomp := hcontOn.comp_continuous continuous_subtype_val
      (fun x : intervalDomainPoint => x.2)
    exact hcomp.congr (fun x => by simp [Function.comp, intervalDomainLift])
  have hbdd :=
    Chemotaxis.Paper2.IntervalDomainM.solution_slice_abs_bddAbove hsol hτ
  refine ⟨⟨by exact hbdd, hcont⟩, ?_⟩
  have : CompactSpace intervalDomainPoint :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hne : (Set.univ : Set intervalDomainPoint).Nonempty :=
    ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMinOn hne hcont.continuousOn
  exact ⟨u τ x₀, hsol.u_pos_prime hτ.1 hτ.2,
    fun x => hx₀ (Set.mem_univ x)⟩
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
open Chemotaxis.Paper2
open Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Endpoint-tail upper blow-up implies the legacy whole-lifetime upper
alternative on every positive horizon. -/
theorem mgeOneFiniteHorizonAlternative_of_upperEndpointTail
    {D : BoundedDomainData} {T : ℝ} {u : ℝ → D.Point → ℝ}
    (hT : 0 < T) (h : UpperEndpointTail D T u) :
    MGeOneFiniteHorizonAlternative D T u := by
  intro M
  obtain ⟨t, x, htS, htT, hx, hM⟩ :=
    h M (T / 2) (half_pos hT) (half_lt_self hT)
  exact ⟨t, x, (half_pos hT).trans htS, htT, hx, hM⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Endpoint-tail floor collapse implies the legacy whole-lifetime floor
alternative on every positive horizon. -/
theorem floorAlternative_of_floorEndpointTail
    {D : BoundedDomainData} {T : ℝ} {u : ℝ → D.Point → ℝ}
    (hT : 0 < T) (h : FloorEndpointTail D T u) :
    ∀ δ > 0, ∃ t x,
      0 < t ∧ t < T ∧ x ∈ D.inside ∧ u t x < δ := by
  intro δ hδ
  obtain ⟨t, x, htS, htT, hx, hsmall⟩ :=
    h δ hδ (T / 2) (half_pos hT) (half_lt_self hT)
  exact ⟨t, x, (half_pos hT).trans htS, htT, hx, hsmall⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Forgetting endpoint localization recovers the original finite-horizon
alternative. -/
theorem finiteHorizonAlternative_of_endpointFiniteHorizonAlternative
    {D : BoundedDomainData} {T : ℝ} {u : ℝ → D.Point → ℝ}
    (hT : 0 < T) (h : EndpointFiniteHorizonAlternative D T u) :
    FiniteHorizonAlternative D T u := by
  rcases h with hupper | hfloor
  · exact Or.inl
      (mgeOneFiniteHorizonAlternative_of_upperEndpointTail hT hupper)
  · exact Or.inr (floorAlternative_of_floorEndpointTail hT hfloor)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A paper-positive classical branch has uniform two-sided bounds on every
strict subhorizon, including the initial end.  The existing pointwise trace
estimate controls a short initial interval; the existing compact-slab theorem
controls the remainder. -/
theorem strictSubhorizon_twoSidedM
    {p : CM2Params} {T S : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (hS0 : 0 < S) (hST : S < T) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
      ∀ t, 0 < t → t ≤ S → ∀ x : intervalDomainPoint,
        c ≤ u t x ∧ |u t x| ≤ M := by
  have hu₀adm :
      BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)) ∧
        Continuous u₀ := by
    simpa [intervalDomainM] using hu₀.admissible
  obtain ⟨eta, heta, heta₀⟩ := hu₀.floor
  obtain ⟨B, hB⟩ := hu₀adm.1
  let c₀ : ℝ := eta / 2
  have hc₀ : 0 < c₀ := half_pos heta
  let M₀ : ℝ := B + 1
  let eps : ℝ := min c₀ 1
  have heps : 0 < eps := lt_min hc₀ one_pos
  obtain ⟨delta, hdelta, hclose⟩ :=
    intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
      hsol htrace hu₀adm.1 heps
  let a : ℝ := min (delta / 2) S
  have ha : 0 < a := lt_min (half_pos hdelta) hS0
  have haS : a ≤ S := min_le_right _ _
  have haDelta : a < delta :=
    (min_le_left (delta / 2) S).trans_lt (half_lt_self hdelta)
  obtain ⟨c₁, M₁, hc₁, hc₁M₁, hslab⟩ :=
    intervalDomainM_u_two_sided_on_compact hsol ha haS hST
  let c : ℝ := min c₀ c₁
  let M : ℝ := max M₀ M₁
  have hc : 0 < c := lt_min hc₀ hc₁
  have hcM : c ≤ M :=
    (min_le_right c₀ c₁).trans
      (hc₁M₁.trans (le_max_right M₀ M₁))
  refine ⟨c, M, hc, hcM, ?_⟩
  intro t ht0 htS x
  by_cases hta : t ≤ a
  · have htDelta : t < delta := hta.trans_lt haDelta
    have hdiff := (hclose t ht0 htDelta x).le
    have hlo₀ : c₀ ≤ u t x := by
      have hneg := neg_le_of_abs_le hdiff
      have hepsc₀ : eps ≤ c₀ := min_le_left _ _
      dsimp [c₀] at *
      linarith [heta₀ x]
    have hup₀ : |u t x| ≤ M₀ := by
      calc
        |u t x| = |(u t x - u₀ x) + u₀ x| := by
          congr 1
          ring
        _ ≤ |u t x - u₀ x| + |u₀ x| := abs_add_le _ _
        _ ≤ 1 + B := add_le_add
          (hdiff.trans (min_le_right c₀ 1)) (hB ⟨x, rfl⟩)
        _ = M₀ := by dsimp [M₀]; ring
    exact ⟨(min_le_left c₀ c₁).trans hlo₀,
      hup₀.trans (le_max_left M₀ M₁)⟩
  · have hat : a ≤ t := le_of_not_ge hta
    have hb := hslab t ⟨hat, htS⟩ x
    exact ⟨(min_le_right c₀ c₁).trans hb.1,
      hb.2.trans (le_max_right M₀ M₁)⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On every strict positive subhorizon, the solution has a finite upper
bound. -/
theorem strictSubhorizon_upper_boundM
    {p : CM2Params} {T S : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (hS0 : 0 < S) (hST : S < T) :
    ∃ B : ℝ, ∀ t, 0 < t → t ≤ S →
      ∀ x : intervalDomainPoint, u t x ≤ B := by
  obtain ⟨c, M, _hc, _hcM, hbounds⟩ :=
    strictSubhorizon_twoSidedM hsol htrace hu₀ hS0 hST
  exact ⟨M, fun t ht0 htS x =>
    (le_abs_self (u t x)).trans (hbounds t ht0 htS x).2⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On every strict positive subhorizon, the solution retains one uniform
positive floor. -/
theorem strictSubhorizon_uniform_floorM
    {p : CM2Params} {T S : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (hS0 : 0 < S) (hST : S < T) :
    ∃ c > 0, ∀ t, 0 < t → t ≤ S →
      ∀ x : intervalDomainPoint, c ≤ u t x := by
  obtain ⟨c, _M, hc, _hcM, hbounds⟩ :=
    strictSubhorizon_twoSidedM hsol htrace hu₀ hS0 hST
  exact ⟨c, hc, fun t ht0 htS x => (hbounds t ht0 htS x).1⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Whole-lifetime upper blow-up is endpoint-local once every strict
subhorizon is known to be bounded. -/
theorem upperEndpointTail_of_mgeOneFiniteHorizonAlternativeM
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (halt : MGeOneFiniteHorizonAlternative intervalDomainM T u) :
    UpperEndpointTail intervalDomainM T u := by
  intro M S hS0 hST
  obtain ⟨B, hB⟩ := strictSubhorizon_upper_boundM
    hsol htrace hu₀ hS0 hST
  obtain ⟨t, x, ht0, htT, hx, hlarge⟩ := halt (max M B)
  have htS : S < t := by
    by_contra hnot
    have htle : t ≤ S := le_of_not_gt hnot
    have huB := hB t ht0 htle x
    linarith [le_max_right M B]
  exact ⟨t, x, htS, htT, hx, (le_max_left M B).trans_lt hlarge⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Whole-lifetime floor collapse is endpoint-local once every strict
subhorizon has a positive floor. -/
theorem floorEndpointTail_of_floorAlternativeM
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (halt : ∀ δ > 0, ∃ t x,
      0 < t ∧ t < T ∧ x ∈ intervalDomainM.inside ∧ u t x < δ) :
    FloorEndpointTail intervalDomainM T u := by
  intro δ hδ S hS0 hST
  obtain ⟨c, hc, hfloor⟩ := strictSubhorizon_uniform_floorM
    hsol htrace hu₀ hS0 hST
  let d : ℝ := min δ c / 2
  have hd : 0 < d := half_pos (lt_min hδ hc)
  obtain ⟨t, x, ht0, htT, hx, hsmall⟩ := halt d hd
  have htS : S < t := by
    by_contra hnot
    have htle : t ≤ S := le_of_not_gt hnot
    have hcx := hfloor t ht0 htle x
    have hdc : d < c := by
      dsimp [d]
      exact (half_lt_self (lt_min hδ hc)).trans_le (min_le_right δ c)
    linarith
  have hdδ : d ≤ δ := by
    dsimp [d]
    exact (half_le_self (le_of_lt (lt_min hδ hc))).trans (min_le_left δ c)
  exact ⟨t, x, htS, htT, hx, hsmall.trans_le hdδ⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The legacy finite-horizon disjunction implies the faithful endpoint-tail
disjunction for an actual solution with its paper-positive initial trace. -/
theorem endpointFiniteHorizonAlternative_of_finiteHorizonAlternativeM
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (halt : FiniteHorizonAlternative intervalDomainM T u) :
    EndpointFiniteHorizonAlternative intervalDomainM T u := by
  rcases halt with hupper | hfloor
  · exact Or.inl
      (upperEndpointTail_of_mgeOneFiniteHorizonAlternativeM
        hsol htrace hu₀ hupper)
  · exact Or.inr
      (floorEndpointTail_of_floorAlternativeM hsol htrace hu₀ hfloor)
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A continuous upper bound on the open unit interval extends to the closed
unit interval.  This is stated for the physical lift, avoiding any dependence
on reducibility of the `BoundedDomainData.Point` projection. -/
theorem continuousOn_le_Icc_of_le_Ioo
    {f : ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hM : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x ≤ M) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ M := by
  intro x hx
  have hx' : x ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  apply le_on_closure hM
  · rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  · exact continuousOn_const
  · exact hx'
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A continuous lower bound on the open unit interval extends to the closed
unit interval. -/
theorem continuousOn_ge_Icc_of_ge_Ioo
    {f : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hc : ∀ x ∈ Set.Ioo (0 : ℝ) 1, c ≤ f x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ f x := by
  intro x hx
  have hx' : x ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  apply le_on_closure hc continuousOn_const
  · rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  · exact hx'
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem solution_slice_le_closed_of_inside_M
    {p : CM2Params} {T t B : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hinside : ∀ x : intervalDomainPoint,
      x ∈ intervalDomainM.inside → u t x ≤ B) :
    ∀ x : intervalDomainPoint, u t x ≤ B := by
  have hcont :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc
      hsol ⟨ht0, htT⟩
  have hIoo : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ B := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hyinside :
        (⟨y, hyIcc⟩ : intervalDomainPoint) ∈ intervalDomainM.inside := by
      exact hy
    simpa [intervalDomainLift, hyIcc] using
      hinside ⟨y, hyIcc⟩ hyinside
  have hclosed := continuousOn_le_Icc_of_le_Ioo hcont hIoo
  intro x
  simpa [intervalDomainLift, x.2] using hclosed x.1 x.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
 theorem solution_slice_ge_closed_of_inside_M
    {p : CM2Params} {T t c : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hinside : ∀ x : intervalDomainPoint,
      x ∈ intervalDomainM.inside → c ≤ u t x) :
    ∀ x : intervalDomainPoint, c ≤ u t x := by
  have hcont :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc
      hsol ⟨ht0, htT⟩
  have hIoo : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      c ≤ intervalDomainLift (u t) y := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hyinside :
        (⟨y, hyIcc⟩ : intervalDomainPoint) ∈ intervalDomainM.inside := by
      exact hy
    simpa [intervalDomainLift, hyIcc] using
      hinside ⟨y, hyIcc⟩ hyinside
  have hclosed := continuousOn_ge_Icc_of_ge_Ioo hcont hIoo
  intro x
  simpa [intervalDomainLift, x.2] using hclosed x.1 x.2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Failure of finite-time upper blow-up supplies the uniform sup-norm bound
needed by the continuation theorem. -/
theorem boundedBeforeM_of_not_mgeOneFiniteHorizonAlternative
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hnot :
      ¬ MGeOneFiniteHorizonAlternative intervalDomainM T u) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  unfold MGeOneFiniteHorizonAlternative at hnot
  push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  refine ⟨M, ?_⟩
  intro t ht0 htT
  change intervalDomainSupNorm (u t) ≤ M
  unfold intervalDomainSupNorm
  apply csSup_le
  · exact ⟨|u t ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩|,
      ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, rfl⟩⟩
  · rintro _ ⟨x, rfl⟩
    change |u t x| ≤ M
    rw [abs_of_pos
      (Chemotaxis.Paper2.IntervalDomainM.u_pos hsol ht0 htT x)]
    exact solution_slice_le_closed_of_inside_M hsol ht0 htT
      (fun y hy => hM t y ht0 htT hy) x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Failure of the floor-collapse branch supplies one positive floor on every
closed spatial slice before the horizon. -/
theorem uniformFloorM_of_not_floorCollapseAlternative
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hnot :
      ¬ (∀ δ > 0, ∃ t x,
        0 < t ∧ t < T ∧
        x ∈ intervalDomainM.inside ∧ u t x < δ)) :
    ∃ c > 0,
      ∀ t, 0 < t → t < T →
        ∀ x : intervalDomainPoint, c ≤ u t x := by
  push Not at hnot
  obtain ⟨c, hc, hfloorInside⟩ := hnot
  refine ⟨c, hc, ?_⟩
  intro t ht0 htT x
  exact solution_slice_ge_closed_of_inside_M hsol ht0 htT
    (fun y hy => hfloorInside t y ht0 htT hy) x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- A bounded faithful branch with a uniform positive floor can be continued
past its current horizon for every positive exponent `m`. -/
theorem reachablePastM_of_bounded_and_uniform_floor
    (p : CM2Params)
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    {T : ℝ} (hT : 0 < T)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbdd : IsPaper2BoundedBefore intervalDomainM T u)
    (hfloor : ∃ c : ℝ, 0 < c ∧
      ∀ t, 0 < t → t < T → ∀ x, c ≤ u t x) :
    ReachablePastM p u₀ T := by
  obtain ⟨c, hc, hpersist⟩ := hfloor
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨B₀, hB₀⟩ := hu₀.admissible.1
  obtain ⟨eta, heta, hetau₀⟩ := hu₀.floor
  let c' : ℝ := min c eta
  have hc' : 0 < c' := lt_min hc heta
  let M : ℝ := max (max B B₀) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu₀_bound : ∀ x, |u₀ x| ≤ M := by
    intro x
    exact (hB₀ (Set.mem_range_self x)).trans
      ((le_max_right B B₀).trans (le_max_left _ _))
  have hu₀_floor : ∀ x, c' ≤ u₀ x := fun x =>
    (min_le_right c eta).trans (hetau₀ x)
  have hslice_bound : ∀ t, 0 < t → t < T → ∀ x, |u t x| ≤ M := by
    intro t ht0 htT x
    have habs : |u t x| ≤ intervalDomainSupNorm (u t) :=
      le_csSup
        (Chemotaxis.Paper2.IntervalDomainM.solution_slice_abs_bddAbove
          hsol ⟨ht0, htT⟩)
        ⟨x, rfl⟩
    exact (habs.trans (hB t ht0 htT)).trans
      ((le_max_left B B₀).trans (le_max_left _ _))
  obtain ⟨delta, hdelta, hfactory⟩ :=
    intervalDomainM_thresholdLocalExistence_positiveStrip_allExponents
      p M c' hM hc'
  by_cases hsmall : T ≤ delta / 2
  · obtain ⟨uw, vw, hsolw, htracew⟩ :=
      hfactory u₀ hu₀.admissible.2 hu₀_bound hu₀_floor
    exact ⟨delta, by linarith, hdelta, uw, vw, hsolw, htracew⟩
  · push Not at hsmall
    let tau : ℝ := T - delta / 4
    have htau0 : 0 < tau := by dsimp [tau]; linarith
    have htauT : tau < T := by dsimp [tau]; linarith
    have htaumem : tau ∈ Set.Ioo (0 : ℝ) T := ⟨htau0, htauT⟩
    have htaupaper : PaperPositiveInitialDatum intervalDomainM (u tau) :=
      classicalSolution_slice_paperPositiveInitialDatumM hsol htaumem
    have htaufloor : ∀ x, c' ≤ u tau x := fun x =>
      (min_le_left c eta).trans (hpersist tau htau0 htauT x)
    obtain ⟨w, z, hsolw, htracew⟩ :=
      hfactory (u tau) htaupaper.admissible.2
        (hslice_bound tau htau0 htauT) htaufloor
    have hshift := classicalSolution_timeShiftM hsol htau0 htauT
    have hshiftTrace := timeShiftInitialTraceM hsol htau0 htauT
    have huniq : IntervalMClassicalSolutionOverlapUniqueAt p (u tau) :=
      intervalMClassicalSolutionOverlapUniqueAt_of_paperPositive htaupaper
    have hmin : min (T - tau) delta = T - tau := by
      rw [min_eq_left]
      dsimp [tau]
      linarith
    have hoverU : ∀ s, tau < s → s < T → ∀ x,
        u s x = w (s - tau) x := by
      intro s hstau hsT x
      have hs := huniq
        { T_pos := by dsimp [tau]; linarith
          u := fun t x => u (t + tau) x
          v := fun t x => v (t + tau) x
          sol := hshift, trace := hshiftTrace }
        { T_pos := hdelta, u := w, v := z, sol := hsolw, trace := htracew }
        (s - tau) (by linarith) (by rw [hmin]; linarith) x
      simpa using hs.1
    have hoverV : ∀ s, tau < s → s < T → ∀ x,
        v s x = z (s - tau) x := by
      intro s hstau hsT x
      have hs := huniq
        { T_pos := by dsimp [tau]; linarith
          u := fun t x => u (t + tau) x
          v := fun t x => v (t + tau) x
          sol := hshift, trace := hshiftTrace }
        { T_pos := hdelta, u := w, v := z, sol := hsolw, trace := htracew }
        (s - tau) (by linarith) (by rw [hmin]; linarith) x
      simpa using hs.2
    let T' : ℝ := T + delta / 2
    have hT' : 0 < T' := by dsimp [T']; linarith
    have hT'le : T' ≤ tau + delta := by dsimp [T', tau]; linarith
    have hsol' :=
      Chemotaxis.Paper2.IntervalDomainMPiecewiseClassical.piecewiseClassicalWorksM
        p hT hdelta htau0 htauT hsol hsolw hoverU hoverV hT' hT'le
    have htrace' : InitialTrace intervalDomainM u₀
        (fun t x => if t < T then u t x else w (t - tau) x) := by
      intro eps heps
      obtain ⟨d, hd, htr⟩ := htrace eps heps
      refine ⟨min d T, lt_min hd hT, ?_⟩
      intro t ht0 htd
      have htT' : t < T := lt_of_lt_of_le htd (min_le_right _ _)
      have htd' : t < d := lt_of_lt_of_le htd (min_le_left _ _)
      have heq :
          (fun x => (if t < T then u t x else w (t - tau) x) - u₀ x) =
          (fun x => u t x - u₀ x) := by
        funext x
        rw [if_pos htT']
      simpa [intervalDomainM, heq] using htr t ht0 htd'
    exact ⟨T', by dsimp [T']; linarith, hT', _, _, hsol', htrace'⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- At the supremum of the faithful reachable horizons, either the population
becomes arbitrarily large or its positive floor collapses. -/
theorem finiteHorizonAlternative_at_finiteMaximalReachableHorizonM
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p
      (finiteMaximalReachableHorizonM p u₀) u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    FiniteHorizonAlternative intervalDomainM
      (finiteMaximalReachableHorizonM p u₀) u := by
  by_contra halt
  have hnotUpper :
      ¬ MGeOneFiniteHorizonAlternative intervalDomainM
        (finiteMaximalReachableHorizonM p u₀) u :=
    fun h => halt (Or.inl h)
  have hnotFloor :
      ¬ (∀ δ > 0, ∃ t x,
        0 < t ∧ t < finiteMaximalReachableHorizonM p u₀ ∧
        x ∈ intervalDomainM.inside ∧ u t x < δ) :=
    fun h => halt (Or.inr h)
  have hbounded :=
    boundedBeforeM_of_not_mgeOneFiniteHorizonAlternative hsol hnotUpper
  obtain ⟨c, hc, hfloor⟩ :=
    uniformFloorM_of_not_floorCollapseAlternative hsol hnotFloor
  have hpast :=
    reachablePastM_of_bounded_and_uniform_floor
      p hu₀ hsol.1 hsol htrace hbounded ⟨c, hc, hfloor⟩
  exact not_reachablePast_finiteMaximalReachableHorizonM hbdd hpast
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- When `m ≥ 1`, the committed minimum-persistence theorem rules out floor
collapse, so a finite maximal horizon forces upper blow-up. -/
theorem mgeOneFiniteHorizonAlternative_at_finiteMaximalReachableHorizonM
    {p : CM2Params}
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (hm : 1 ≤ p.m)
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p
      (finiteMaximalReachableHorizonM p u₀) u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    MGeOneFiniteHorizonAlternative intervalDomainM
      (finiteMaximalReachableHorizonM p u₀) u := by
  by_contra hnot
  have hbounded :=
    boundedBeforeM_of_not_mgeOneFiniteHorizonAlternative hsol hnot
  have hpast :=
    reachablePastM_of_bounded p hm hu₀ hsol.1 hsol htrace hbounded
  exact not_reachablePast_finiteMaximalReachableHorizonM hbdd hpast
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Every paper-positive datum has the canonical finite/global continuation
dichotomy for all positive exponents in `CM2Params`. -/
theorem canonicalMaximalContinuationM
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀) :
    CanonicalMaximalContinuationM p u₀ := by
  obtain ⟨T, hT, u, v, hsol, htrace⟩ :=
    intervalDomainM_localExistence_paperPositive_allExponents p u₀ hu₀
  have hne : (reachableClassicalHorizonSetM p u₀).Nonempty :=
    ⟨T, hT, u, v, hsol, htrace⟩
  have huniq : IntervalMClassicalSolutionOverlapUniqueAt p u₀ :=
    intervalMClassicalSolutionOverlapUniqueAt_of_paperPositive hu₀
  by_cases hbdd : BddAbove (reachableClassicalHorizonSetM p u₀)
  · refine Or.inr ⟨hbdd, ?_⟩
    obtain ⟨U, V, hsolMax, htraceMax⟩ :=
      realize_at_finiteMaximalReachableHorizonM_of_overlapUnique
        huniq hbdd hne
    have halt := finiteHorizonAlternative_at_finiteMaximalReachableHorizonM
      hu₀ hbdd hsolMax htraceMax
    refine ⟨U, V, hsolMax, htraceMax,
      endpointFiniteHorizonAlternative_of_finiteHorizonAlternativeM
        hsolMax htraceMax hu₀ halt, ?_⟩
    · intro hm
      have hmge :=
        mgeOneFiniteHorizonAlternative_at_finiteMaximalReachableHorizonM
          hu₀ hm hbdd hsolMax htraceMax
      exact upperEndpointTail_of_mgeOneFiniteHorizonAlternativeM
        hsolMax htraceMax hu₀ hmge
  · refine Or.inl ⟨hbdd, ?_⟩
    have hreach := reachableArbitrarilyLongM_of_not_bddAbove hbdd
    obtain ⟨U, V, hglobal, htraceGlobal⟩ :=
      globalSolutionM_of_reachableArbitrarilyLong_of_overlapUniqueAt
        huniq hreach
    exact ⟨U, V, hglobal, htraceGlobal⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Compatibility with the maximal-continuation carrier consumed by the
corrected Paper 2 headline theorems. -/
theorem paper2MaximalContinuation_intervalDomainM_nonempty
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀) :
    Nonempty (Paper2MaximalContinuation intervalDomainM p u₀) := by
  rcases canonicalMaximalContinuationM p u₀ hu₀ with
    ⟨_hnbdd, U, V, hglobal, htrace⟩ |
      ⟨_hbdd, U, V, hsol, htrace, haltEndpoint, hmgeEndpoint⟩
  · exact ⟨Paper2MaximalContinuation.global U V hglobal htrace⟩
  · exact ⟨Paper2MaximalContinuation.finite
      (finiteMaximalReachableHorizonM p u₀) U V hsol.1
      hsol htrace
      (finiteHorizonAlternative_of_endpointFiniteHorizonAlternative
        hsol.1 haltEndpoint)
      (fun hm => mgeOneFiniteHorizonAlternative_of_upperEndpointTail
        hsol.1 (hmgeEndpoint hm))⟩
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainMChiNonposBound
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A finite-horizon supremum bound contradicts the faithful upper blow-up
alternative.  Spatial boundedness comes from the classical slice itself, so
no extra sup-norm-control hypothesis is carried. -/
 theorem not_mgeOneFiniteHorizonAlternativeM_of_boundedBefore
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hbdd : IsPaper2BoundedBefore intervalDomainM T u) :
    ¬ MGeOneFiniteHorizonAlternative intervalDomainM T u := by
  intro hblow
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨t, x, ht0, htT, _hx, hlt⟩ := hblow M
  have habs : |u t x| ≤ intervalDomainM.supNorm (u t) := by
    change |u t x| ≤ intervalDomainSupNorm (u t)
    unfold intervalDomainSupNorm
    exact le_csSup (solution_slice_abs_bddAbove hsol ⟨ht0, htT⟩) ⟨x, rfl⟩
  have hpoint : u t x ≤ intervalDomainM.supNorm (u t) :=
    (le_abs_self (u t x)).trans habs
  exact not_lt_of_ge (hpoint.trans (hM t ht0 htT)) hlt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every canonical maximal-continuation carrier in the slow-diffusion regime
is bounded in the sense appropriate to its finite or global branch. -/
theorem correctedTheorem12_slowBranch_intervalDomainM
    (p : CM2Params)
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hbeta : 1 ≤ p.β) (hm1 : p.m < 1) :
    ∀ u₀ : intervalDomainPoint → ℝ,
      PaperPositiveInitialDatum intervalDomainM u₀ →
        Nonempty (Paper2MaximalContinuation intervalDomainM p u₀) ∧
          ∀ branch : Paper2MaximalContinuation intervalDomainM p u₀,
            branch.IsBounded := by
  intro u₀ hu₀
  constructor
  · exact paper2MaximalContinuation_intervalDomainM_nonempty p u₀ hu₀
  · intro branch
    cases branch with
    | finite T U V _hT hsol htrace _halt _hmge =>
        exact slow_bounded_before
          hguard hu₀.toPositive hsol htrace hbeta hm1
    | global U V hglobal htrace =>
        exact slow_bounded_global
          hguard hu₀.toPositive hglobal htrace hbeta hm1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- In the critical regime every canonical maximal-continuation carrier is
global and bounded, for either sign of the sensitivity. -/
theorem correctedTheorem12_criticalBranch_intervalDomainM
    (p : CM2Params)
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hbeta : 1 ≤ p.β) (hm : p.m = 1)
    (hthreshold : p.χ₀ < chiBeta p) :
    ∀ u₀ : intervalDomainPoint → ℝ,
      PaperPositiveInitialDatum intervalDomainM u₀ →
        Nonempty (Paper2MaximalContinuation intervalDomainM p u₀) ∧
          ∀ branch : Paper2MaximalContinuation intervalDomainM p u₀,
            branch.IsGlobal ∧ branch.IsBounded := by
  intro u₀ hu₀
  constructor
  · exact paper2MaximalContinuation_intervalDomainM_nonempty p u₀ hu₀
  · intro branch
    cases branch with
    | global U V hglobal htrace =>
        constructor
        · exact True.intro
        · by_cases hchi : 0 < p.χ₀
          · exact critical_bounded_global_positive_restarted_affine
              hguard hu₀.toPositive hglobal htrace hbeta hm hchi hthreshold
          · exact critical_bounded_global_nonpos
              hguard (le_of_not_gt hchi) hm hu₀.toPositive hglobal htrace
    | finite T U V _hT hsol htrace _halt hmge =>
        have hbdd : IsPaper2BoundedBefore intervalDomainM T U := by
          by_cases hchi : 0 < p.χ₀
          · exact critical_bounded_before_positive_restarted_affine
              hguard hu₀.toPositive hsol htrace hbeta hm hchi hthreshold
          · exact critical_bounded_before_nonpos
              hguard (le_of_not_gt hchi) hm hu₀.toPositive hsol htrace
        have hfalse : False :=
          (not_mgeOneFiniteHorizonAlternativeM_of_boundedBefore hsol hbdd)
            (hmge (by rw [hm]))
        exact False.elim hfalse
end Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds
end
end

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMTheorem12GlobalBounds
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainMChiNonposBound
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) :
    CorrectedTheorem_1_2 intervalDomainM p := by
  intro hguard hbeta
  constructor
  · intro _hm0 hm1
    exact correctedTheorem12_slowBranch_intervalDomainM
      p hguard hbeta hm1
  · intro hm hthreshold
    exact correctedTheorem12_criticalBranch_intervalDomainM
      p hguard hbeta hm hthreshold
