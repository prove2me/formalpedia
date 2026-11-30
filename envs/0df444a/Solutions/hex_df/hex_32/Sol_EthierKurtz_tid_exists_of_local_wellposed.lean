-- Prove2me | solution 1 for EthierKurtz.tid_exists_of_local_wellposed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:41:13.276678+00:00
-- url     : https://prove2.me/submissions/d807047f-2b7f-4832-aa2d-fa2304d1022d

import Definitions.hex_f6.hex_9d.Def_EthierKurtz_EL_support_nonexplosion
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction unitInterval
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
lemma el_cover {d : ℕ} (rr : (E d) → ℝ) (hrr : ∀ x, 0 < rr x) :
    ∃ cen : ℕ → E d, ∀ x, ∃ j, dist x (cen j) < rr (cen j) / 8 := by
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : E d => Metric.ball x (rr x / 8))
    (fun x => Metric.ball_mem_nhds x (by have := hrr x; positivity))
  have hne : s.Nonempty := by
    have : (0 : E d) ∈ ⋃ x ∈ s, Metric.ball x (rr x / 8) := by rw [hcov]; trivial
    simp only [mem_iUnion] at this
    obtain ⟨x, hx, _⟩ := this
    exact ⟨x, hx⟩
  obtain ⟨cen, rfl⟩ := hs.exists_eq_range hne
  refine ⟨cen, fun x => ?_⟩
  have : x ∈ ⋃ y ∈ range cen, Metric.ball y (rr y / 8) := by rw [hcov]; trivial
  simp only [mem_iUnion, mem_range, exists_prop] at this
  obtain ⟨y, ⟨j, rfl⟩, hx⟩ := this
  exact ⟨j, hx⟩
section patch
variable {d : ℕ}
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ) (ξ0 : I → E d)
open Classical in
lemma el_patch (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    (μ : Measure (E d)) (hξ : Measurable ξ0) (hrad : ∀ N k, 0 < rad N k)
    (hall : ∀ j, SolvesUpTo a b μ Pinf (Xs A B cen rad ξ0 j) (τs A B cen rad ξ0 j))
    (hτ : ∀ᵐ w ∂Pinf, ∀ T : ℕ, ∃ j, (T : ℝ≥0) ≤ τs A B cen rad ξ0 j w) :
    ∃ X : ℝ≥0 → Om → E d, (∀ w, Continuous (fun t => X t w)) ∧
      SolvesTimeInhomogeneousDiffusion a b μ Pinf X := by
  obtain ⟨G, hGdef⟩ : ∃ G : Set Om,
      G = {w | ∀ T : ℕ, ∃ j, (T : ℝ≥0) ≤ τs A B cen rad ξ0 j w} := ⟨_, rfl⟩
  have hmem : ∀ w, w ∈ G ↔ ∀ T : ℕ, ∃ j, (T : ℝ≥0) ≤ τs A B cen rad ξ0 j w := fun w => by
    rw [hGdef]; rfl
  have hτm : ∀ j, Measurable (fun w => ((τs A B cen rad ξ0 j w : ℚ≥0) : ℝ≥0)) := fun j =>
    measurable_cast_nnrat.comp (sInv_stage A B cen rad ξ0 hξ hrad j).2.2.2.1
  have hGm : MeasurableSet G := by
    have e : G = ⋂ T : ℕ, ⋃ j, {w | (T : ℝ≥0) ≤ τs A B cen rad ξ0 j w} := by
      ext w; simp [hmem]
    rw [e]
    exact MeasurableSet.iInter fun T => MeasurableSet.iUnion fun j =>
      measurableSet_le measurable_const (hτm j)
  have hpex : ∀ z : ℝ≥0 × Om, ∃ j, (z.1 ≤ τs A B cen rad ξ0 j z.2 ∨ z.2 ∉ G) := by
    intro z
    by_cases hz : z.2 ∈ G
    · obtain ⟨j, hj⟩ := (hmem _).1 hz ⌈z.1⌉₊
      exact ⟨j, Or.inl ((Nat.le_ceil _).trans hj)⟩
    · exact ⟨0, Or.inr hz⟩
  obtain ⟨Xl, hXl⟩ : ∃ Xl : ℝ≥0 → Om → E d, Xl = fun t w =>
      if w ∈ G then Xs A B cen rad ξ0 (Nat.find (hpex (t, w))) t w else ξ0 (w 0) := ⟨_, rfl⟩
  have hkey : ∀ w ∈ G, ∀ (t : ℝ≥0) (j : ℕ), t ≤ (τs A B cen rad ξ0 j w : ℝ≥0) →
      Xl t w = Xs A B cen rad ξ0 j t w := by
    intro w hw t j hj
    have h0 := Nat.find_spec (hpex (t, w))
    have h0' : t ≤ (τs A B cen rad ξ0 (Nat.find (hpex (t, w))) w : ℝ≥0) :=
      h0.resolve_right (not_not.2 hw)
    rw [hXl]
    simp only [if_pos hw]
    rw [← Xs_agree A B cen rad ξ0 (le_max_left _ j) w h0',
      ← Xs_agree A B cen rad ξ0 (le_max_right _ j) w hj]
  have hcont : ∀ w, Continuous (fun t => Xl t w) := by
    intro w
    by_cases hw : w ∈ G
    · rw [continuous_iff_continuousAt]
      intro t₀
      obtain ⟨j, hj⟩ := (hmem w).1 hw (⌈t₀⌉₊ + 1)
      have hc : Continuous (fun t => Xs A B cen rad ξ0 j t w) :=
        (sInv_stage A B cen rad ξ0 hξ hrad j).2.2.2.2.1 w
      have hlt : t₀ < ((⌈t₀⌉₊ + 1 : ℕ) : ℝ≥0) := by
        push_cast; exact (Nat.le_ceil t₀).trans_lt (lt_add_one _)
      have hev : (fun t => Xs A B cen rad ξ0 j t w) =ᶠ[𝓝 t₀] (fun t => Xl t w) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        exact (hkey w hw t j (le_of_lt (lt_of_lt_of_le ht hj))).symm
      exact hc.continuousAt.congr hev
    · rw [hXl]
      simp only [if_neg hw]
      exact continuous_const
  have hXm : Measurable (fun z : ℝ≥0 × Om => Xl z.1 z.2) := by
    have h1 : Measurable (fun z : ℝ≥0 × Om => Xs A B cen rad ξ0 (Nat.find (hpex z)) z.1 z.2) := by
      apply Measurable.find (f := fun j (z : ℝ≥0 × Om) => Xs A B cen rad ξ0 j z.1 z.2)
      · intro j; exact (sInv_stage A B cen rad ξ0 hξ hrad j).2.2.1
      · intro j
        exact (measurableSet_le measurable_fst ((hτm j).comp measurable_snd)).union
          (hGm.compl.preimage measurable_snd)
    have h2 : Measurable (fun z : ℝ≥0 × Om => ξ0 (z.2 0)) :=
      hξ.comp ((measurable_pi_apply 0).comp measurable_snd)
    rw [hXl]
    exact Measurable.ite (p := fun z : ℝ≥0 × Om => z.2 ∈ G) (hGm.preimage measurable_snd) h1 h2
  have hX0 : ∀ w, Xl 0 w = ξ0 (w 0) := by
    intro w
    by_cases hw : w ∈ G
    · rw [hkey w hw 0 0 bot_le, Xs_zero A B cen rad ξ0 hξ hrad]
    · rw [hXl]; simp only [if_neg hw]
  have hlaw : Pinf.map (Xl 0) = μ := by
    have e : Xl 0 = Xs A B cen rad ξ0 0 0 :=
      funext fun w => by rw [hX0, Xs_zero A B cen rad ξ0 hξ hrad]
    rw [e]; exact (hall 0).2.2.1
  refine ⟨Xl, hcont, hXm, hlaw, ?_⟩
  intro f hf hfc s t hst n rr hrr h
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Om) hgb hf hfc t
  obtain ⟨Hb, hHb⟩ : ∃ Hb : ℝ, Hb = ∏ i, ‖h i‖ := ⟨_, rfl⟩
  have hprod : ∀ (Y : ℝ≥0 → Om → E d) w, |∏ i, h i (Y (rr i) w)| ≤ Hb := by
    intro Y w
    rw [hHb, Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => by
      rw [← Real.norm_eq_abs]; exact (h i).norm_coe_le_norm _)
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → Om → ℝ, F = fun j w =>
      mpInc a b f (Xs A B cen rad ξ0 j) (min s ((τs A B cen rad ξ0 j w : ℚ≥0) : ℝ≥0))
        (min t ((τs A B cen rad ξ0 j w : ℚ≥0) : ℝ≥0)) w *
        ∏ i, h i (Xs A B cen rad ξ0 j (rr i) w) := ⟨_, rfl⟩
  have hF0 : ∀ j, ∫ w, F j w ∂Pinf = 0 := fun j => by
    rw [hFdef]; exact (hall j).2.2.2 f hf hfc s t hst n rr hrr h
  have hFm : ∀ j, AEStronglyMeasurable (F j) Pinf := by
    intro j
    have hXj := (sInv_stage A B cen rad ξ0 hξ hrad j).2.2.1
    have m1 := measurable_mpInc_var hgb ha hb hXj hf hfc (measurable_const.min (hτm j))
      (measurable_const.min (hτm j)) (α := fun w => min s ((τs A B cen rad ξ0 j w : ℚ≥0) : ℝ≥0))
      (β := fun w => min t ((τs A B cen rad ξ0 j w : ℚ≥0) : ℝ≥0))
    have m2 : Measurable (fun w => ∏ i, h i (Xs A B cen rad ξ0 j (rr i) w)) :=
      Finset.measurable_prod _ fun i _ =>
        (h i).continuous.measurable.comp (hXj.comp (measurable_const.prodMk measurable_id))
    rw [hFdef]
    exact (m1.mul m2).aestronglyMeasurable
  have hbnd : ∀ j w, ‖F j w‖ ≤ C * Hb := by
    intro j w
    rw [hFdef, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC _ _ _ (min_le_min_right _ hst) (min_le_left _ _) w) (hprod _ w)
      (abs_nonneg _) hC0
  have hlim : ∀ᵐ w ∂Pinf, Tendsto (fun j => F j w) atTop
      (𝓝 (mpInc a b f Xl s t w * ∏ i, h i (Xl (rr i) w))) := by
    filter_upwards [hτ] with w hw
    have hwG : w ∈ G := (hmem w).2 hw
    obtain ⟨j0, hj0⟩ := hw ⌈t⌉₊
    have ht0 : t ≤ (τs A B cen rad ξ0 j0 w : ℝ≥0) := (Nat.le_ceil t).trans hj0
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j0] with j hj
    have htj : t ≤ (τs A B cen rad ξ0 j w : ℝ≥0) :=
      ht0.trans (by exact_mod_cast τs_mono A B cen rad ξ0 hj w)
    have hsj : s ≤ (τs A B cen rad ξ0 j w : ℝ≥0) := hst.trans htj
    rw [hFdef]
    simp only [min_eq_left hsj, min_eq_left htj]
    congr 1
    · exact mpInc_congr hst (fun u _ hu => hkey w hwG u j (hu.trans htj)) (fun u _ _ => ⟨rfl, rfl⟩)
    · exact Finset.prod_congr rfl fun i _ => by rw [hkey w hwG (rr i) j ((hrr i).trans hsj)]
  have hT := tendsto_integral_of_dominated_convergence (fun _ => C * Hb) hFm
    (integrable_const _) (fun j => ae_of_all _ (hbnd j)) hlim
  simp only [hF0] at hT
  have := tendsto_nhds_unique tendsto_const_nhds hT
  simpa [mpInc, PI_Gf_eq] using this.symm
end patch
theorem el_main (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hgrowth : ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (hloc : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), ∃ r : ℝ, 0 < r ∧
      ∃ (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Measurable a' ∧ Measurable b' ∧ (∀ z u, 0 ≤ inner ℝ u (a' z u)) ∧
        (∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M) ∧
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), t ≤ T → ‖x - x₀‖ < r →
          a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x)) ∧
        (∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∃ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∃ P : Measure Ω, IsProbabilityMeasure P ∧
              ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) ∧
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X) ∧
        ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∀ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∀ P : Measure Ω, IsProbabilityMeasure P →
              ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) →
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X →
                ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
                  letI : MeasurableSpace Ω' := m'
                  ∀ Q : Measure Ω', IsProbabilityMeasure Q →
                    ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                      (∀ w, Continuous (fun t => Y t w)) →
                      SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                        (fun z => b' (s + z.1, z.2)) ν Q Y →
                      ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          (∀ w, Continuous (fun t => X t w)) ∧
          SolvesTimeInhomogeneousDiffusion a b μ P X := by
  obtain ⟨K, hK⟩ := hgrowth
  have hgr : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ max K 0 * (1 + ‖x‖ ^ 2) ∧ inner ℝ x (b (t, x)) ≤ max K 0 * (1 + ‖x‖ ^ 2) := by
    intro t x
    have hpos : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by positivity
    exact ⟨(hK t x).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos),
      (hK t x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)⟩
  choose r hr a' b' ha' hb' hnn' hbd' hagr' hex' hun' using hloc
  have hcov0 : ∀ N : ℕ, ∃ c : ℕ → E d, ∀ x, ∃ k, dist x (c k) < r (c k) (N : ℝ≥0) / 8 :=
    fun N => el_cover (fun x => r x N) (fun x => hr x N)
  choose cen hcov using hcov0
  obtain ⟨φ, hφm, hφ⟩ := Kernel.exists_measurable_map_eq_unitInterval
    (Kernel.const Unit μ)
  have hξ : Measurable (φ ()) := hφm.of_uncurry_left
  have hμ : (volume : Measure I).map (φ ()) = μ := by rw [hφ ()]; simp
  have hgb : GB a b := GB_of_local hlocal
  have hrad : ∀ N k, 0 < r (cen N k) (N : ℝ≥0) := fun N k => hr _ _
  have hA : ∀ N k, Measurable (a' (cen N k) (N : ℝ≥0)) := fun N k => ha' _ _
  have hB : ∀ N k, Measurable (b' (cen N k) (N : ℝ≥0)) := fun N k => hb' _ _
  have hbd : ∀ N k, ∃ M : ℝ, ∀ z, ‖a' (cen N k) (N : ℝ≥0) z‖ ≤ M ∧
      ‖b' (cen N k) (N : ℝ≥0) z‖ ≤ M := fun N k => hbd' _ _
  have hagr : ∀ (N k : ℕ) (t : ℝ≥0) (x : E d), t ≤ (N : ℝ≥0) →
      dist x (cen N k) < r (cen N k) (N : ℝ≥0) →
      a' (cen N k) (N : ℝ≥0) (t, x) = a (t, x) ∧ b' (cen N k) (N : ℝ≥0) (t, x) = b (t, x) :=
    fun N k t x ht hx => hagr' _ _ t x ht (by rwa [← dist_eq_norm])
  have hex : ∀ N k (s : ℝ≥0) (ν : Measure (E d)), IsProbabilityMeasure ν →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion
              (fun z => a' (cen N k) (N : ℝ≥0) (s + z.1, z.2))
              (fun z => b' (cen N k) (N : ℝ≥0) (s + z.1, z.2)) ν P X :=
    fun N k s ν hν => hex' _ _ s ν hν
  have hall := fun j => upTo_stage (fun N k => a' (cen N k) (N : ℝ≥0))
    (fun N k => b' (cen N k) (N : ℝ≥0)) cen (fun N k => r (cen N k) (N : ℝ≥0)) (φ ())
    ha hb hgb hA hB hbd hagr hrad hcov hex μ hξ hμ j
  have hτ := tau_unbounded (fun N k => a' (cen N k) (N : ℝ≥0))
    (fun N k => b' (cen N k) (N : ℝ≥0)) cen (fun N k => r (cen N k) (N : ℝ≥0)) (φ ())
    ha hb hnonneg hlocal (le_max_right K 0) hgr hA hB hbd hagr hrad hcov hex μ hξ hμ
  obtain ⟨X, hXc, hX⟩ := el_patch (fun N k => a' (cen N k) (N : ℝ≥0))
    (fun N k => b' (cen N k) (N : ℝ≥0)) cen (fun N k => r (cen N k) (N : ℝ≥0)) (φ ())
    ha hb hgb μ hξ hrad hall hτ
  exact ⟨Om, inferInstance, Pinf, inferInstance, X, hXc, hX⟩
end EthierKurtz.EL
open MeasureTheory Filter EthierKurtz
open scoped NNReal Topology ContDiff
theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hgrowth : ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (hloc : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), ∃ r : ℝ, 0 < r ∧
      ∃ (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Measurable a' ∧ Measurable b' ∧ (∀ z u, 0 ≤ inner ℝ u (a' z u)) ∧
        (∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M) ∧
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), t ≤ T → ‖x - x₀‖ < r →
          a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x)) ∧
        (∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∃ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∃ P : Measure Ω, IsProbabilityMeasure P ∧
              ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) ∧
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X) ∧
        ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∀ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∀ P : Measure Ω, IsProbabilityMeasure P →
              ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) →
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X →
                ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
                  letI : MeasurableSpace Ω' := m'
                  ∀ Q : Measure Ω', IsProbabilityMeasure Q →
                    ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                      (∀ w, Continuous (fun t => Y t w)) →
                      SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                        (fun z => b' (s + z.1, z.2)) ν Q Y →
                      ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          (∀ w, Continuous (fun t => X t w)) ∧
          SolvesTimeInhomogeneousDiffusion a b μ P X :=
  EthierKurtz.EL.el_main d a b ha hb hnonneg hlocal hgrowth hloc μ
