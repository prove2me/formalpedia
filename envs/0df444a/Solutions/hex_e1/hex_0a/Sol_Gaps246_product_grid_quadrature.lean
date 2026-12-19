-- Prove2me | solution 1 for Gaps246.product_grid_quadrature
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T07:24:47.802669+00:00
-- url     : https://prove2.me/submissions/fa674773-d0b5-4241-b44c-b3f7d61423ba

import Mathlib
open Finset Filter MeasureTheory
open scoped Topology
def cube (k : ℕ) (c : ℝ) : Set (Fin k → ℝ) := Set.Icc 0 (fun _ => c)
set_option maxHeartbeats 3200000 in
theorem solution {k : ℕ} (T : ℕ → Finset ℕ) (a t : ℕ → ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ht : ∀ᶠ N in atTop, (∀ n ∈ T N, 0 ≤ a N n ∧ t N n ∈ Set.Icc 0 c) ∧
      ∀ i ∈ T N, ∀ j ∈ T N, i ≤ j → t N i ≤ t N j)
    (hcdf : ∀ z ∈ Set.Icc 0 c, Tendsto (fun N => ∑ n ∈ T N with t N n ≤ z, a N n) atTop (𝓝 z))
    (f : ℕ → (Fin k → ℝ) → ℝ) (g : (Fin k → ℝ) → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ᶠ N in atTop, ∀ x ∈ (Set.Icc (0 : Fin k → ℝ) (fun _ => c)), |f N x| ≤ M)
    (hg : ∀ᵐ x : Fin k → ℝ, x ∈ (Set.Icc (0 : Fin k → ℝ) (fun _ => c)) →
      ∀ y : ℕ → Fin k → ℝ, Tendsto y atTop (𝓝 x) → Tendsto (fun N => f N (y N)) atTop (𝓝 (g x))) :
    Tendsto (fun N => ∑ r ∈ Fintype.piFinset (fun _ : Fin k => T N),
      f N (fun i => t N (r i)) * ∏ i, a N (r i)) atTop (𝓝 (∫ x in (Set.Icc (0 : Fin k → ℝ) (fun _ => c)), g x)) := by
  classical
  let L := fun N n => ∑ j ∈ T N with j < n, a N j
  let U := fun N n => ∑ j ∈ T N with j ≤ n, a N j
  let A := fun N => ∑ j ∈ T N, a N j
  have ha : Tendsto A atTop (𝓝 c) := by
    refine (hcdf c ⟨hc.le,le_rfl⟩).congr' ?_
    filter_upwards [ht] with N hN
    rw [filter_true_of_mem (fun j hj => (hN.1 j hj).2.2)]
  have hw (N n) (hn : n ∈ T N) : U N n - L N n = a N n := by
    have e : (T N).filter (· ≤ n) = insert n ((T N).filter (· < n)) := by
      ext j; simp only [mem_filter,mem_insert]; grind
    unfold U L
    rw [e,sum_insert (by simp),add_sub_cancel_right]
  let D := fun N => Fintype.piFinset (fun _ : Fin k => T N)
  let B := fun N (r : Fin k → ℕ) => Set.pi Set.univ (fun i => Set.Ioc (L N (r i)) (U N (r i)))
  let v := fun N (r : Fin k → ℕ) => f N (fun i => t N (r i))
  let H := fun N (x : Fin k → ℝ) => ∑ r ∈ D N, (B N r).indicator (fun _ => v N r) x
  have bm (N r) : MeasurableSet (B N r) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hi (N r) : Integrable ((B N r).indicator (fun _ => v N r)) volume := by
    rw [integrable_indicator_iff (bm N r)]
    refine integrableOn_const ?_
    exact (measure_mono (show B N r ⊆ Set.Icc (fun i => L N (r i)) (fun i => U N (r i)) from
      fun x hx => ⟨fun i => (hx i trivial).1.le,fun i => (hx i trivial).2⟩)).trans_lt isCompact_Icc.measure_lt_top |>.ne
  have hnn : ∀ᶠ N in atTop, ∀ n ∈ T N, 0 ≤ a N n :=
    ht.mono fun N h n hn => (h.1 n hn).1
  have ord (N) (hn : ∀ n ∈ T N, 0 ≤ a N n) (i j : ℕ) (h : i < j) : U N i ≤ L N j :=
    sum_le_sum_of_subset_of_nonneg (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      lt_of_le_of_lt (mem_filter.mp hx).2 h⟩) (fun _ hx _ => hn _ (mem_filter.mp hx).1)
  have heval (N) (hn : ∀ n ∈ T N, 0 ≤ a N n) (x) (r) (hr : r ∈ D N) (hx : x ∈ B N r) :
      H N x = v N r := by
    unfold H
    rw [sum_eq_single_of_mem r hr,Set.indicator_of_mem hx]
    intro s _ hsr
    apply Set.indicator_of_notMem
    intro hy
    obtain ⟨i,h⟩ := Function.ne_iff.mp hsr
    rcases lt_or_gt_of_ne h with h|h
    · exact (not_lt.mpr ((hy i trivial).2.trans (ord N hn _ _ h))) (hx i trivial).1
    · exact (not_lt.mpr ((hx i trivial).2.trans (ord N hn _ _ h))) (hy i trivial).1
  have hz (N x) (h : ∀ r ∈ D N, x ∉ B N r) : H N x = 0 :=
    sum_eq_zero fun r hr => Set.indicator_of_notMem (h r hr) _
  have sub (N) (hn : ∀ n ∈ T N, 0 ≤ a N n) (r) (x) (hx : x ∈ B N r) :
      ∀ i, 0 < x i ∧ x i ≤ A N := by
    intro i
    exact ⟨lt_of_le_of_lt (sum_nonneg fun j hj => hn j (mem_filter.mp hj).1) (hx i trivial).1,
      (hx i trivial).2.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j hj _ => hn j hj))⟩
  let Q := cube k (c+1)
  have hQ : IsCompact Q := isCompact_Icc
  have hdom : ∀ᶠ N in atTop, ∀ᵐ x ∂volume, ‖H N x‖ ≤ Q.indicator (fun _ => M) x := by
    filter_upwards [ht,hnn,hb,ha.eventually (gt_mem_nhds (show c < c+1 by linarith))] with N hN hn hbN hA
    apply Eventually.of_forall
    intro x
    by_cases h : ∃ r ∈ D N, x ∈ B N r
    · obtain ⟨r,hr,hx⟩ := h
      have hq : x ∈ Q := ⟨fun i => (sub N hn r x hx i).1.le,
        fun i => (sub N hn r x hx i).2.trans (le_of_lt hA)⟩
      rw [heval N hn x r hr hx,Real.norm_eq_abs,Set.indicator_of_mem hq]
      have ht' := fun i => (hN.1 _ (Fintype.mem_piFinset.mp hr i)).2
      exact hbN _ ⟨fun i => (ht' i).1,fun i => (ht' i).2⟩
    · push Not at h
      rw [hz N x h,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hM) _
  have findcell (N) (hn : ∀ n ∈ T N, 0 ≤ a N n) (z : ℝ) (hz0 : 0 < z) (hzA : z ≤ A N) :
      ∃ n ∈ T N, z ∈ Set.Ioc (L N n) (U N n) := by
    have hex : ∃ n, z ≤ U N n := by
      refine ⟨(T N).sup id,?_⟩
      unfold U
      rw [filter_true_of_mem (fun j hj => show j ≤ (T N).sup id from le_sup (f := id) hj)]
      exact hzA
    let n := Nat.find hex
    have hu : z ≤ U N n := Nat.find_spec hex
    have hl : L N n < z := by
      by_cases h : n = 0
      · simpa [L,h] using hz0
      have he : L N n = U N (n-1) := by
        unfold L U
        congr 1
        exact filter_congr fun j _ => by omega
      rw [he]
      exact lt_of_not_ge (Nat.find_min hex (show n-1 < n by omega))
    have hm : n ∈ T N := by
      by_contra h
      have he : U N n = L N n := by
        unfold U L
        congr 1
        exact filter_congr fun j hj => by have : j ≠ n := by rintro rfl; contradiction
                                          omega
      rw [he] at hu
      exact hl.not_ge hu
    exact ⟨n,hm,hl,hu⟩
  have hpt : ∀ᵐ x ∂volume, Tendsto (fun N => H N x) atTop (𝓝 ((cube k c).indicator g x)) := by
    have he (z : ℝ) : ∀ᵐ x : Fin k → ℝ, ∀ i, x i ≠ z :=
      ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin k => (volume : Measure ℝ)) i z
    filter_upwards [hg,he 0,he c] with x hx h0 h1
    by_cases h : x ∈ cube k c
    · rw [Set.indicator_of_mem h]
      have hxl (i) : 0 < x i := lt_of_le_of_ne (h.1 i) (h0 i).symm
      have hxu (i) : x i < c := lt_of_le_of_ne (h.2 i) (h1 i)
      have ex : ∀ᶠ N in atTop, ∃ r ∈ D N, x ∈ B N r := by
        filter_upwards [hnn,eventually_all.mpr (fun i => ha.eventually (lt_mem_nhds (hxu i)))] with N hn hy
        choose r hr hh using fun i => findcell N hn (x i) (hxl i) (le_of_lt (hy i))
        exact ⟨r,Fintype.mem_piFinset.mpr hr,fun i _ => hh i⟩
      let r := fun N => if h : ∃ r ∈ D N, x ∈ B N r then h.choose else 0
      have hr : ∀ᶠ N in atTop, r N ∈ D N ∧ x ∈ B N (r N) := by
        filter_upwards [ex] with N hn
        simpa only [r,dif_pos hn] using hn.choose_spec
      let y := fun N i => t N (r N i)
      have hy : Tendsto y atTop (𝓝 x) := by
        apply tendsto_pi_nhds.mpr
        intro i
        refine tendsto_order.mpr ⟨fun z hz' => ?_,fun z hz' => ?_⟩
        · let b := max 0 z
          have hb : b < x i := max_lt (hxl i) hz'
          filter_upwards [hr,ht,(hcdf b ⟨le_max_left _ _,(hb.trans (hxu i)).le⟩).eventually
            (gt_mem_nhds hb)] with N hn hN hsmall
          have hi := Fintype.mem_piFinset.mp hn.1 i
          by_contra! hbad
          have hu : U N (r N i) ≤ ∑ j ∈ T N with t N j ≤ b, a N j := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ hj _ => (hN.1 _ (mem_filter.mp hj).1).1)
            intro j hj
            obtain ⟨hj,hji⟩ := mem_filter.mp hj
            exact mem_filter.mpr ⟨hj,(hN.2 _ hj _ hi hji).trans (hbad.trans (le_max_right _ _))⟩
          exact (not_lt.mpr ((hn.2 i trivial).2.trans hu)) hsmall
        · obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (hxu i) hz')
          filter_upwards [hr,ht,(hcdf b ⟨((hxl i).trans hb).le,(hb'.trans_le (min_le_left _ _)).le⟩).eventually
            (lt_mem_nhds hb)] with N hn hN hlarge
          have hi := Fintype.mem_piFinset.mp hn.1 i
          by_contra! hbad
          have hl : (∑ j ∈ T N with t N j ≤ b, a N j) ≤ L N (r N i) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ hj _ => (hN.1 _ (mem_filter.mp hj).1).1)
            intro j hj
            obtain ⟨hj,hji⟩ := mem_filter.mp hj
            refine mem_filter.mpr ⟨hj,lt_of_not_ge fun hge => ?_⟩
            exact (hb'.trans_le (min_le_right _ _)).not_ge (hbad.trans ((hN.2 _ hi _ hj hge).trans hji))
          exact (hn.2 i trivial).1.not_ge ((le_of_lt hlarge).trans hl)
      refine (hx h y hy).congr' ?_
      filter_upwards [hr,hnn] with N hn hh
      exact (heval N hh x _ hn.1 hn.2).symm
    · rw [Set.indicator_of_notMem h]
      change ¬ ((∀ i, (0:ℝ) ≤ x i) ∧ (∀ i, x i ≤ c)) at h
      refine tendsto_const_nhds.congr' ?_
      by_cases h' : ∀ i, x i ≤ c
      · filter_upwards [hnn] with N hn
        exact (hz N x (fun r _ hh => h ⟨fun i => (sub N hn r x hh i).1.le,h'⟩)).symm
      · push Not at h'
        obtain ⟨i,hi⟩ := h'
        filter_upwards [hnn,ha.eventually (gt_mem_nhds hi)] with N hn hA
        exact (hz N x (fun r _ hh => (not_lt.mpr (sub N hn r x hh i).2) hA)).symm
  have hconv := tendsto_integral_filter_of_dominated_convergence (F := H)
    (Q.indicator (fun _ => M))
    (Eventually.of_forall fun N => (integrable_finsetSum _ (fun r _ => hi N r)).aestronglyMeasurable)
    hdom (by rw [integrable_indicator_iff hQ.measurableSet]; exact integrableOn_const hQ.measure_lt_top.ne) hpt
  rw [integral_indicator (show MeasurableSet (cube k c) from isCompact_Icc.measurableSet)] at hconv
  refine hconv.congr' ?_
  filter_upwards [hnn] with N hn
  unfold H
  rw [integral_finsetSum _ (fun r _ => hi N r)]
  refine sum_congr rfl fun r hr => ?_
  have hvol : volume.real (B N r) = ∏ i, a N (r i) := by
    unfold B
    rw [measureReal_def,volume_pi_pi,ENNReal.toReal_prod]
    refine prod_congr rfl fun i _ => ?_
    have hri := Fintype.mem_piFinset.mp hr i
    rw [Real.volume_Ioc,hw N _ hri,ENNReal.toReal_ofReal (hn _ hri)]
  rw [integral_indicator (bm N r),setIntegral_const,hvol,smul_eq_mul,mul_comm]
