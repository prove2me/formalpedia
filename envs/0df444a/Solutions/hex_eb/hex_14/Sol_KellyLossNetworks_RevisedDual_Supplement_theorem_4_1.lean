-- Prove2me | solution 1 for KellyLossNetworks.RevisedDual.Supplement.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:50:54.981805+00:00
-- url     : https://prove2.me/submissions/9d7779bf-eea4-4d11-b73e-4b7196793325

import Definitions.hex_dd.hex_a9.Def_KellyLossNetworks_RevisedDual_Supplement_NetworkChains

open scoped NNReal ENNReal

open MeasureTheory

open KellyLossNetworks
open KellyLossNetworks.RevisedDual
open KellyLossNetworks.RevisedDual.Supplement
set_option maxHeartbeats 0

/-- Kelly (1991), Theorem 4.1, p. 344: full functional law of large
numbers and unique limiting flow for every convergent initial law.
**Formalization Note.** The finite process is the genuine route-count Markov chain, with
simultaneous release of all links held by each call. Path-law convergence uses the J1
bounded-continuous-test characterization. The ODE is in integral form; the limit has
continuous paths. Fixed route/trial parameters are independent of J. Small J outside the
network's sampling domain are irrelevant to the limit. -/
theorem solution (C w : ℕ) (lam : ℝ) (hw : 1 ≤ w) (hlam : 0 ≤ lam)
    (P : (J : ℕ) → Measure (RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w))))
    (hP : ∀ J, max 1 w ≤ J → RandomRateChain (P J) (networkGenerator (starArrival J C w lam)))
    (rho : Measure (Fin (C+1) → ℝ)) [IsProbabilityMeasure rho]
    (hrho : rho (simplex C) = 1)
    (hinit : WeakInitial (fun J => (empiricalLaw (P J)).map (fun x => x 0)) rho) :
    ∃ F : (Fin (C+1) → ℝ) → (ℝ≥0 → (Fin (C+1) → ℝ)),
      Measurable F ∧
      (∀ z ∈ simplex C,
        FluidSolution (starBirth C w lam) z (F z) ∧
        ∀ x, FluidSolution (starBirth C w lam) z x → x = F z) ∧
      WeakJ1 (fun J => empiricalLaw (P J)) (rho.map F) := by
        set_option maxHeartbeats 1000000 in
          set_option backward.isDefEq.respectTransparency false in
          classical
          have hprob : ∀ᶠ J in Filter.atTop, IsProbabilityMeasure (P J) := by
            filter_upwards [Filter.eventually_ge_atTop (max 1 w)] with J hJ
            exact (hP J hJ).1
          have hemp_simplex : ∀ J, 0 < J → ∀ a : NetworkState J C (starRoutes J w),
              empirical a ∈ simplex C := by
            intro J hJ a
            have hJreal : (0 : ℝ) < J := by exact_mod_cast hJ
            let occ : Fin J → Fin (C+1) := fun j => ⟨linkOccupancy a j, Nat.lt_succ_iff.mpr (a.2.2 j)⟩
            have hcard : (∑ n : Fin (C+1), (Finset.univ.filter (fun j : Fin J => linkOccupancy a j = n.val)).card) = J := by
              have hh := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin J))
                (Finset.univ : Finset (Fin (C+1))) occ
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and, occ, Fin.ext_iff, Finset.sum_const_zero, Finset.filter_true, Finset.card_univ, Fintype.card_fin] using hh
            constructor
            · intro n
              exact div_nonneg (Nat.cast_nonneg _) hJreal.le
            · change (∑ n : Fin (C+1),
                  ((Finset.univ.filter (fun j : Fin J => linkOccupancy a j = n.val)).card : ℝ) / J) = 1
              rw [← Finset.sum_div, ← Nat.cast_sum, hcard, div_self (ne_of_gt hJreal)]
          have hemp_meas : ∀ J, Measurable (fun x : RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)) =>
              fun t : ℝ≥0 => empirical (x.1 t)) := by
            intro J
            apply measurable_pi_lambda
            intro t
            have heval : Measurable (fun x : RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)) => x.1 t) := by
              apply Measurable.of_comap_le
              exact le_iSup (fun u : ℝ≥0 => MeasurableSpace.comap
                (fun x : RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)) => x.1 u) inferInstance) t
            have hem : Measurable (fun a : NetworkState J C (starRoutes J w) => empirical a) :=
              Measurable.of_comap_le le_top
            exact hem.comp heval
          have hemp_prob : ∀ᶠ J in Filter.atTop, IsProbabilityMeasure (empiricalLaw (P J)) := by
            filter_upwards [hprob] with J hJ
            haveI := hJ
            exact Measure.isProbabilityMeasure_map (hemp_meas J).aemeasurable
          by_cases hC : C = 0
          · subst C
            let e : Fin (0 + 1) → ℝ := fun _ => 1
            have hsimp : simplex 0 = {e} := by
              ext z
              simp only [simplex, Set.mem_setOf_eq, Set.mem_singleton_iff]
              constructor
              · intro hz
                funext i
                have hi : i = 0 := by omega
                simpa [hi, e] using hz.2
              · rintro rfl
                simp [e]
            have he : e ∈ simplex 0 := by rw [hsimp]; exact Set.mem_singleton e
            have hfl : ∀ z ∈ simplex 0,
                FluidSolution (starBirth 0 w lam) z (fun _ => e) ∧
                ∀ x, FluidSolution (starBirth 0 w lam) z x → x = fun _ => e := by
              intro z hz
              have hze : z = e := by simpa [hsimp] using hz
              subst z
              constructor
              · refine ⟨continuous_const, rfl, fun _ => he, ?_⟩
                intro n
                exact Fin.elim0 n
              · intro x hx
                funext t
                simpa [hsimp] using hx.2.2.1 t
            have hemp : ∀ J, 0 < J → ∀ a : NetworkState J 0 (starRoutes J w),
                empirical a = e := by
              intro J hJ a
              funext n
              have hn : n.val = 0 := by omega
              have hoc : ∀ j : Fin J, linkOccupancy a j = 0 := by
                intro j
                exact Nat.eq_zero_of_le_zero (a.2.2 j)
              simp [empirical, hn, hoc, e, ne_of_gt hJ]
            refine ⟨fun _ _ => e, measurable_const, hfl, ?_⟩
            intro f hf hb hc
            have hfinite : ∀ᶠ J in Filter.atTop,
                empiricalLaw (P J) = Measure.dirac (fun _ : ℝ≥0 => e) := by
              filter_upwards [Filter.eventually_ge_atTop (max 1 w)] with J hJ
              haveI : IsProbabilityMeasure (P J) := (hP J hJ).1
              have hJpos : 0 < J := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hJ)
              have hmap : (fun x : RBMSensitivity.Cadlag (NetworkState J 0 (starRoutes J w)) =>
                  fun t => empirical (x.1 t)) = (fun _ => fun _ : ℝ≥0 => e) := by
                funext x t
                exact hemp J hJpos (x.1 t)
              simp [empiricalLaw, hmap]
            have hrmap : rho.map (fun (_ : Fin (0+1) → ℝ) (_ : ℝ≥0) => e) = Measure.dirac (fun _ : ℝ≥0 => e) := by
              simp
            rw [hrmap, integral_dirac' _ _ hf.stronglyMeasurable]
            apply Filter.Tendsto.congr' _ tendsto_const_nhds
            filter_upwards [hfinite] with J hJ
            simp only [hJ, integral_dirac' _ _ hf.stronglyMeasurable]
          · have hcoordinate : ∀ z ∈ simplex C, ∀ n, 0 ≤ z n ∧ z n ≤ 1 := by
              intro z hz n
              refine ⟨hz.1 n, ?_⟩
              calc
                z n ≤ ∑ i, z i := Finset.single_le_sum (fun i _ => hz.1 i) (Finset.mem_univ n)
                _ = 1 := hz.2
            let A : (Fin (C+1) → ℝ) →ₗ[ℝ] (Fin (C+1) → ℝ) :=
              { toFun := fun x n => ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), x m
                map_add' := by intro x y; ext n; simp [Finset.sum_add_distrib]
                map_smul' := by intro r x; ext n; simp [Finset.mul_sum] }
            have hAinj : Function.Injective A := by
              intro x y hxy
              have hstep : ∀ k : ℕ, ∀ n : Fin (C+1), n.val = k → x n = y n := by
                intro k
                induction k using Nat.strong_induction_on with
                | h k ih =>
                  intro n hn
                  have hnmem : n ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val) := by simp
                  have heq := congrFun hxy n
                  change (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), x m) =
                    (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), y m) at heq
                  rw [← Finset.add_sum_erase _ _ hnmem, ← Finset.add_sum_erase _ _ hnmem] at heq
                  have hrest : (∑ m ∈ (Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val)).erase n, x m) =
                      ∑ m ∈ (Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val)).erase n, y m := by
                    apply Finset.sum_congr rfl
                    intro m hm
                    have hmn : m.val < n.val := by
                      have hh := Finset.mem_erase.mp hm
                      have hle := (Finset.mem_filter.mp hh.2).2
                      have hne : m.val ≠ n.val := fun h => hh.1 (Fin.ext h)
                      omega
                    exact ih m.val (by omega) m rfl
                  linarith
              ext n
              exact hstep n.val n rfl
            let B : (Fin (C+1) → ℝ) ≃L[ℝ] (Fin (C+1) → ℝ) :=
              (LinearEquiv.ofBijective A ⟨hAinj, LinearMap.injective_iff_surjective.mp hAinj⟩).toContinuousLinearEquiv
            have hBA : ∀ z, B z = A z := by intro z; rfl
            have hAB : ∀ z, B.symm (A z) = z := by intro z; exact B.symm_apply_apply z
            have hAbound : ∀ z ∈ simplex C, A z ∈ Metric.closedBall 0 1 := by
              intro z hz
              rw [Metric.mem_closedBall, dist_zero_right]
              apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
              intro n
              change |∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), z m| ≤ 1
              rw [abs_of_nonneg (Finset.sum_nonneg (fun m _ => hz.1 m))]
              calc
                (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), z m) ≤ ∑ m, z m := by
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m _ _ => hz.1 m)
                _ = 1 := hz.2
            let V : (Fin (C+1) → ℝ) → (Fin (C+1) → ℝ) := fun z n =>
              if hn : n.val < C then
                ((n.val + 1 : ℕ) : ℝ) * z (Fin.succ ⟨n.val, hn⟩) -
                  starBirth C w lam z ⟨n.val, hn⟩ * z (Fin.castSucc ⟨n.val, hn⟩)
              else 0
            have hVsmooth : ContDiff ℝ 1 V := by
              apply contDiff_pi.2
              intro n
              dsimp [V, starBirth]
              split_ifs <;> fun_prop
            let H : (Fin (C+1) → ℝ) → (Fin (C+1) → ℝ) := fun z => V (B.symm z)
            have hHsmooth : ContDiff ℝ 1 H := hVsmooth.comp B.symm.contDiff
            obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K H (Metric.closedBall 0 1) :=
              hHsmooth.contDiffOn.exists_lipschitzOnWith (by norm_num)
                (convex_closedBall (0 : Fin (C+1) → ℝ) 1) (isCompact_closedBall _ _)
            let G : (Fin (C+1) → ℝ) → (ℝ≥0 → (Fin (C+1) → ℝ)) → ℝ → (Fin (C+1) → ℝ) :=
              fun z x t n => A z n + ∫ u in (0 : ℝ)..t, V (x (Real.toNNReal u)) n
            have hGrep : ∀ z ∈ simplex C, ∀ x, FluidSolution (starBirth C w lam) z x →
                ∀ t : ℝ, 0 ≤ t → G z x t = A (x (Real.toNNReal t)) := by
              intro z hz x hx t ht
              funext n
              by_cases hn : n.val < C
              · simpa [G, A, V, hn, Real.coe_toNNReal _ ht] using
                  (hx.2.2.2 ⟨n.val, hn⟩ (Real.toNNReal t)).symm
              · have hnlast : n.val = C := by omega
                have hfilter : Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val) = Finset.univ := by
                  ext m
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro _; trivial
                  · intro _
                    simpa only [hnlast] using Nat.le_of_lt_succ m.isLt
                simp only [G, V, dif_neg hn, intervalIntegral.integral_zero, add_zero]
                change (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), z m) =
                  ∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), x (Real.toNNReal t) m
                rw [hfilter]
                exact hz.2.trans (hx.2.2.1 (Real.toNNReal t)).2.symm
            have hGderiv : ∀ z x, FluidSolution (starBirth C w lam) z x →
                ∀ t : ℝ, HasDerivAt (G z x) (V (x (Real.toNNReal t))) t := by
              intro z x hx t
              have hc : Continuous (fun u : ℝ => V (x (Real.toNNReal u))) :=
                hVsmooth.continuous.comp (hx.1.comp continuous_real_toNNReal)
              apply hasDerivAt_pi.2
              intro n
              have hcn : Continuous (fun u : ℝ => V (x (Real.toNNReal u)) n) := (continuous_apply n).comp hc
              exact (intervalIntegral.integral_hasDerivAt_right (hcn.intervalIntegrable 0 t)
                hcn.stronglyMeasurable.stronglyMeasurableAtFilter hcn.continuousAt).const_add (A z n)
            have hunique : ∀ z ∈ simplex C, ∀ x y,
                FluidSolution (starBirth C w lam) z x →
                FluidSolution (starBirth C w lam) z y → x = y := by
              intro z hz x y hx hy
              funext t
              apply hAinj
              have hGx : Continuous (G z x) := continuous_iff_continuousAt.2 (fun u => (hGderiv z x hx u).continuousAt)
              have hGy : Continuous (G z y) := continuous_iff_continuousAt.2 (fun u => (hGderiv z y hy u).continuousAt)
              have hxde : ∀ u ∈ Set.Ico (0 : ℝ) (t : ℝ),
                  HasDerivWithinAt (G z x) (H (G z x u)) (Set.Ici u) u := by
                intro u hu
                rw [hGrep z hz x hx u hu.1]
                simpa [H, hAB] using (hGderiv z x hx u).hasDerivWithinAt (s := Set.Ici u)
              have hyde : ∀ u ∈ Set.Ico (0 : ℝ) (t : ℝ),
                  HasDerivWithinAt (G z y) (H (G z y u)) (Set.Ici u) u := by
                intro u hu
                rw [hGrep z hz y hy u hu.1]
                simpa [H, hAB] using (hGderiv z y hy u).hasDerivWithinAt (s := Set.Ici u)
              have heq : Set.EqOn (G z x) (G z y) (Set.Icc (0 : ℝ) (t : ℝ)) := by
                apply ODE_solution_unique_of_mem_Icc_right
                  (v := fun _ => H) (s := fun _ => Metric.closedBall 0 1)
                  (fun _ _ => hK) hGx.continuousOn hxde
                  (fun u hu => ?_) hGy.continuousOn hyde (fun u hu => ?_)
                · simp [G]
                · rw [hGrep z hz x hx u hu.1]
                  exact hAbound _ (hx.2.2.1 _)
                · rw [hGrep z hz y hy u hu.1]
                  exact hAbound _ (hy.2.2.1 _)
              have hh := heq ⟨t.2, le_rfl⟩
              simpa [hGrep z hz x hx (t : ℝ) t.2, hGrep z hz y hy (t : ℝ) t.2] using hh
            have hBinv : ∀ v : Fin (C+1) → ℝ, ∀ n : Fin (C+1),
                B.symm v n = v n - (if hn : 0 < n.val then v ⟨n.val - 1, by omega⟩ else 0) := by
              intro v n
              have hcum : (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val), B.symm v m) = v n := by
                exact congrFun (B.apply_symm_apply v) n
              by_cases hn : 0 < n.val
              · let p : Fin (C+1) := ⟨n.val - 1, by omega⟩
                have hfilter : Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val) =
                    insert n (Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ p.val)) := by
                  ext m
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
                  dsimp [p]
                  omega
                have hnot : n ∉ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ p.val) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  dsimp [p]
                  omega
                have hprev : (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ p.val), B.symm v m) = v p :=
                  congrFun (B.apply_symm_apply v) p
                rw [hfilter, Finset.sum_insert hnot, hprev] at hcum
                simpa only [dif_pos hn] using (eq_sub_iff_add_eq.mpr hcum)
              · have hnzero : n.val = 0 := by omega
                have hfilter : Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val) = {n} := by
                  ext m
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
                  omega
                simpa only [hfilter, Finset.sum_singleton, dif_neg hn, sub_zero] using hcum
            let clip : (Fin (C+1) → ℝ) → (Fin (C+1) → ℝ) := fun z n => min 1 (max 0 (z n))
            have hcliprange : ∀ z n, 0 ≤ clip z n ∧ clip z n ≤ 1 := by
              intro z n
              exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
            have hclipball : ∀ z, clip z ∈ Metric.closedBall 0 1 := by
              intro z
              rw [Metric.mem_closedBall, dist_zero_right]
              apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
              intro n
              simpa only [Real.norm_eq_abs, abs_of_nonneg (hcliprange z n).1] using (hcliprange z n).2
            have hcliplip : LipschitzWith 1 clip := by
              apply LipschitzWith.of_dist_le_mul
              intro z y
              simp only [NNReal.coe_one, one_mul]
              apply (dist_pi_le_iff dist_nonneg).2
              intro n
              have hs : LipschitzWith 1 (fun a : ℝ => min 1 (max 0 a)) :=
                (LipschitzWith.id.const_max 0).const_min 1
              have hh : dist (clip z n) (clip y n) ≤ dist (z n) (y n) := by
                simpa [clip] using hs.dist_le_mul (z n) (y n)
              exact hh.trans (dist_le_pi_dist z y n)
            let W : (Fin (C+1) → ℝ) → (Fin (C+1) → ℝ) := fun z => B.symm (V (clip z))
            have hVlip : ∃ K, LipschitzOnWith K V (Metric.closedBall 0 1) :=
              hVsmooth.contDiffOn.exists_lipschitzOnWith (by norm_num)
                (convex_closedBall (0 : Fin (C+1) → ℝ) 1) (isCompact_closedBall _ _)
            obtain ⟨K', hK'⟩ := hVlip
            have hWlip : LipschitzWith (‖B.symm.toContinuousLinearMap‖₊ * K') W := by
              have hlip : LipschitzWith K' (fun z => V (clip z)) := by
                rw [lipschitzWith_iff_dist_le_mul]
                intro z y
                calc
                  dist (V (clip z)) (V (clip y)) ≤ K' * dist (clip z) (clip y) :=
                    hK'.dist_le_mul _ (hclipball z) _ (hclipball y)
                  _ ≤ K' * dist z y := by gcongr; simpa using hcliplip.dist_le_mul z y
              exact B.symm.toContinuousLinearMap.lipschitz.comp hlip
            obtain ⟨L₀, hL₀⟩ : ∃ L : ℝ, ∀ z ∈ Metric.closedBall (0 : Fin (C+1) → ℝ) 1,
                ‖B.symm (V z)‖ ≤ L :=
              (isCompact_closedBall _ _).exists_bound_of_continuousOn
                (B.symm.continuous.comp hVsmooth.continuous).continuousOn
            let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
            have hWbound : ∀ z, ‖W z‖ ≤ L := by
              intro z
              exact (hL₀ (clip z) (hclipball z)).trans (le_max_left _ _)
            have hWmass : ∀ z, ∑ n, W z n = 0 := by
              intro z
              have hh := congrFun (B.apply_symm_apply (V (clip z))) (Fin.last C)
              have hfilter : Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ (Fin.last C).val) = Finset.univ := by
                ext m
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
                exact ⟨fun _ => trivial, fun _ => Nat.le_of_lt_succ m.isLt⟩
              change (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ (Fin.last C).val), W z m) = V (clip z) (Fin.last C) at hh
              rw [hfilter] at hh
              simpa [V] using hh
            have hWnonneg : ∀ z n, z n ≤ 0 → 0 ≤ W z n := by
              intro z n hn
              have hnclip : clip z n = 0 := by simp [clip, max_eq_left hn]
              have hb : 0 ≤ lam * (1 - clip z (Fin.last C)) ^ (w-1) :=
                mul_nonneg hlam (pow_nonneg (sub_nonneg.mpr (hcliprange z _).2) _)
              rw [show W z n = B.symm (V (clip z)) n from rfl, hBinv]
              have hc : 0 ≤ V (clip z) n := by
                dsimp [V, starBirth]
                split_ifs with hnc
                · have heqn : (⟨n.val, hnc⟩ : Fin C).castSucc = n := by ext; rfl
                  rw [hnclip, mul_zero, sub_zero]
                  exact mul_nonneg (Nat.cast_nonneg _) (hcliprange z _).1
                · exact le_rfl
              have hp : (if hp : 0 < n.val then V (clip z) ⟨n.val-1, by omega⟩ else 0) ≤ 0 := by
                split_ifs with hpos
                · have hpred : n.val - 1 < C := by omega
                  have hsucc : (⟨n.val-1, hpred⟩ : Fin C).succ = n := by ext; simp; omega
                  simp only [V, dif_pos hpred, hsucc, hnclip, mul_zero, zero_sub, starBirth]
                  exact neg_nonpos.mpr (mul_nonneg hb (hcliprange z _).1)
                · exact le_rfl
              linarith
            have hWglobal : ∀ z : Fin (C+1) → ℝ, ∃ α : ℝ → (Fin (C+1) → ℝ),
                α 0 = z ∧ ∀ t, HasDerivAt α (W (α t)) t := by
              intro z
              have hlocal : ∀ T : ℝ≥0, ∃ α : ℝ → (Fin (C+1) → ℝ), α 0 = z ∧
                  ∀ t ∈ Set.Icc (-(T : ℝ)) (T : ℝ),
                    HasDerivWithinAt α (W (α t)) (Set.Icc (-(T : ℝ)) (T : ℝ)) t := by
                intro T
                have hpic : IsPicardLindelof (fun _ : ℝ => W)
                    (⟨0, by constructor <;> linarith [T.2]⟩ : Set.Icc (-(T : ℝ)) (T : ℝ)) z
                    (L * T) 0 L (‖B.symm.toContinuousLinearMap‖₊ * K') := by
                  constructor
                  · intro _ _; exact hWlip.lipschitzOnWith
                  · intro _ _; exact continuous_const.continuousOn
                  · intro _ _ y _; exact hWbound y
                  · simp
                exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
              choose α hα using hlocal
              have hagree : ∀ T S : ℝ≥0, ∀ t : ℝ, |t| < T → |t| < S → α T t = α S t := by
                intro T S t ht hs
                let R : ℝ := min (T : ℝ) (S : ℝ)
                have hRpos : 0 < R := lt_min (lt_of_le_of_lt (abs_nonneg t) ht) (lt_of_le_of_lt (abs_nonneg t) hs)
                have hR : ∀ u ∈ Set.Ioo (-R) R, u ∈ Set.Ioo (-(T : ℝ)) (T : ℝ) ∧
                    u ∈ Set.Ioo (-(S : ℝ)) (S : ℝ) := by
                  intro u hu
                  dsimp [R] at hu
                  constructor <;> constructor <;> linarith [hu.1, hu.2, min_le_left (T : ℝ) (S : ℝ), min_le_right (T : ℝ) (S : ℝ)]
                have hde : ∀ U : ℝ≥0, ∀ u ∈ Set.Ioo (-(U : ℝ)) (U : ℝ), HasDerivAt (α U) (W (α U u)) u := by
                  intro U u hu
                  exact ((hα U).2 u ⟨le_of_lt hu.1, le_of_lt hu.2⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
                apply ODE_solution_unique_of_mem_Ioo (v := fun _ => W) (s := fun _ => Set.univ)
                  (a := -R) (b := R) (t₀ := 0) (K := ‖B.symm.toContinuousLinearMap‖₊ * K')
                  (fun _ _ => hWlip.lipschitzOnWith) (by constructor <;> linarith)
                  (fun u hu => ⟨hde T u (hR u hu).1, Set.mem_univ _⟩)
                  (fun u hu => ⟨hde S u (hR u hu).2, Set.mem_univ _⟩)
                  ((hα T).1.trans (hα S).1.symm)
                have htr : |t| < R := lt_min ht hs
                exact ⟨(abs_lt.mp htr).1, (abs_lt.mp htr).2⟩
              let β : ℝ → (Fin (C+1) → ℝ) := fun t => α ⟨|t| + 1, by positivity⟩ t
              refine ⟨β, ?_, ?_⟩
              · exact (hα _).1
              · intro t
                let T : ℝ≥0 := ⟨|t| + 2, by positivity⟩
                have ht : |t| < (T : ℝ) := by change |t| < |t| + 2; linarith
                have heq : β =ᶠ[nhds t] α T := by
                  have hn : ∀ᶠ u in nhds t, |u| < (T : ℝ) :=
                    (isOpen_lt continuous_abs continuous_const).mem_nhds ht
                  filter_upwards [hn] with u hu
                  exact hagree ⟨|u| + 1, by positivity⟩ T u (by change |u| < |u| + 1; linarith) hu
                have htmem : t ∈ Set.Ioo (-(T : ℝ)) (T : ℝ) := abs_lt.mp ht
                have hd := ((hα T).2 t ⟨htmem.1.le, htmem.2.le⟩).hasDerivAt (Icc_mem_nhds htmem.1 htmem.2)
                have het : β t = α T t := heq.eq_of_nhds
                rw [het]
                exact hd.congr_of_eventuallyEq heq
            choose α hα using hWglobal
            have hαcont : ∀ z, Continuous (α z) := by
              intro z
              exact continuous_iff_continuousAt.2 (fun t => ((hα z).2 t).continuousAt)
            have hαmass : ∀ z ∈ simplex C, ∀ t : ℝ, ∑ n, α z t n = 1 := by
              intro z hz t
              have hd : ∀ u, HasDerivAt (fun u => ∑ n, α z u n) 0 u := by
                intro u
                have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun n _ => hasDerivAt_pi.1 ((hα z).2 u) n)
                simpa only [hWmass] using hd
              have heq := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
              simpa [(hα z).1] using heq.trans (by simpa [(hα z).1] using hz.2)
            have hαnonneg : ∀ z ∈ simplex C, ∀ t : ℝ, 0 ≤ t → ∀ n, 0 ≤ α z t n := by
              intro z hz t ht n
              suffices hn : -α z t n ≤ 0 by linarith
              apply le_of_forall_pos_le_add
              intro ε hε
              let δ : ℝ := ε / (t + 1)
              have htp : 0 < t + 1 := by linarith
              have hδ : 0 < δ := div_pos hε htp
              have hf : Continuous (fun u => -α z u n) := ((continuous_apply n).comp (hαcont z)).neg
              have hd : ∀ u, HasDerivAt (fun u => -α z u n) (-W (α z u) n) u := by
                intro u
                exact (hasDerivAt_pi.1 ((hα z).2 u) n).neg
              have hb : ∀ u, HasDerivAt (fun u => δ * (u + 1)) δ u := by
                intro u
                simpa using ((hasDerivAt_id u).add_const 1).const_mul δ
              have hbound := image_le_of_deriv_right_lt_deriv_boundary
                (a := 0) (b := t) hf.continuousOn (fun u _ => (hd u).hasDerivWithinAt)
                (B := fun u => δ * (u + 1)) (B' := fun _ => δ)
                (by rw [(hα z).1]; linarith [hz.1 n]) hb
                (fun u hu heq => by
                  have hun : α z u n ≤ 0 := by
                    have hp : 0 < δ * (u + 1) := mul_pos hδ (by linarith [hu.1])
                    linarith
                  have hh := hWnonneg (α z u) n hun
                  linarith)
                (x := t) ⟨ht, le_rfl⟩
              simpa only [δ, div_mul_cancel₀ _ (ne_of_gt htp), zero_add] using hbound
            have hαsimplex : ∀ z ∈ simplex C, ∀ t : ℝ, 0 ≤ t → α z t ∈ simplex C := by
              intro z hz t ht
              exact ⟨hαnonneg z hz t ht, hαmass z hz t⟩
            have hclipfix : ∀ z ∈ simplex C, clip z = z := by
              intro z hz
              funext n
              simp only [clip, max_eq_right (hcoordinate z hz n).1, min_eq_right (hcoordinate z hz n).2]
            let F : (Fin (C+1) → ℝ) → (ℝ≥0 → (Fin (C+1) → ℝ)) := fun z t => α z t
            have hFlipschitz : ∀ t : ℝ≥0, LipschitzWith
                ⟨Real.exp ((‖B.symm.toContinuousLinearMap‖₊ * K' : ℝ≥0) * (t : ℝ)), (Real.exp_pos _).le⟩
                (fun z => F z t) := by
              intro t
              apply LipschitzWith.of_dist_le_mul
              intro z y
              have hh := dist_le_of_trajectories_ODE (v := fun _ => W)
                (a := 0) (b := (t : ℝ)) (δ := dist z y) (fun _ => hWlip)
                (hαcont z).continuousOn (fun u _ => ((hα z).2 u).hasDerivWithinAt)
                (hαcont y).continuousOn (fun u _ => ((hα y).2 u).hasDerivWithinAt)
                (by simp only [(hα z).1, (hα y).1, le_refl]) (t : ℝ) ⟨t.2, le_rfl⟩
              change dist (α z (t : ℝ)) (α y (t : ℝ)) ≤
                Real.exp ((‖B.symm.toContinuousLinearMap‖₊ * K' : ℝ≥0) * (t : ℝ)) * dist z y
              simpa only [sub_zero, mul_comm] using hh
            have hFmeas : Measurable F := by
              exact measurable_pi_lambda _ (fun t => (hFlipschitz t).continuous.measurable)
            have hFsol : ∀ z ∈ simplex C, FluidSolution (starBirth C w lam) z (F z) := by
              intro z hz
              refine ⟨(hαcont z).comp NNReal.continuous_coe, (hα z).1,
                (fun t => hαsimplex z hz t t.2), ?_⟩
              intro n t
              have hc : Continuous (fun u : ℝ => V (clip (α z u)) n.castSucc) :=
                (continuous_apply n.castSucc).comp (hVsmooth.continuous.comp (hcliplip.continuous.comp (hαcont z)))
              have hd : ∀ u, HasDerivAt (fun u => A (α z u) n.castSucc)
                  (V (clip (α z u)) n.castSucc) u := by
                intro u
                have hh := B.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u ((hα z).2 u)
                have hh' : HasDerivAt (fun u => A (α z u)) (V (clip (α z u))) u := by
                  change HasDerivAt (fun u => B (α z u)) (B (B.symm (V (clip (α z u))))) u at hh
                  rw [B.apply_symm_apply] at hh
                  simpa only [hBA] using hh
                exact hasDerivAt_pi.1 hh' n.castSucc
              have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t : ℝ))
                (fun u _ => hd u) (hc.intervalIntegrable 0 (t : ℝ))
              have hint : (∫ u in (0 : ℝ)..(t : ℝ), V (clip (α z u)) n.castSucc) =
                  ∫ u in (0 : ℝ)..(t : ℝ),
                    ((n.val + 1 : ℕ) : ℝ) * F z (Real.toNNReal u) n.succ -
                      starBirth C w lam (F z (Real.toNNReal u)) n * F z (Real.toNNReal u) n.castSucc := by
                apply intervalIntegral.integral_congr
                intro u hu
                have hu0 : 0 ≤ u := (Set.uIcc_of_le t.2 ▸ hu).1
                dsimp only
                rw [hclipfix _ (hαsimplex z hz u hu0)]
                simp [V, n.isLt, F, Real.coe_toNNReal _ hu0]
                left
                congr 1
              rw [hint, (hα z).1] at hi
              change A (F z t) n.castSucc = A z n.castSucc + _
              linarith
            have hFcont : ∀ z, Continuous (F z) := fun z => (hαcont z).comp NNReal.continuous_coe
            let XF : (Fin (C+1) → ℝ) → RBMSensitivity.Cadlag (Fin (C+1) → ℝ) := fun z =>
              ⟨F z, by
                intro t
                exact ⟨(hFcont z).continuousAt.continuousWithinAt,
                  ⟨F z t, (hFcont z).continuousAt.tendsto.mono_left inf_le_left⟩⟩⟩
            have hFJ1 : ∀ zs : ℕ → (Fin (C+1) → ℝ), ∀ z,
                Filter.Tendsto zs Filter.atTop (nhds z) → J1Converges (fun k => XF (zs k)) (XF z) := by
              intro zs z hzs T hT _ ε hε
              let M : ℝ := Real.exp ((‖B.symm.toContinuousLinearMap‖₊ * K' : ℝ≥0) * (T : ℝ))
              have hM : 0 < M := Real.exp_pos _
              have hevent : ∀ᶠ k in Filter.atTop, dist (zs k) z < ε / M :=
                hzs.eventually (Metric.ball_mem_nhds z (div_pos hε hM))
              filter_upwards [hevent] with k hk
              refine ⟨OrderIso.refl _, ?_⟩
              intro t
              refine ⟨by simpa using hε, ?_⟩
              change dist (F (zs k) t.val) (F z t.val) < ε
              have hl := (hFlipschitz t.val).dist_le_mul (zs k) z
              have hexp : Real.exp ((‖B.symm.toContinuousLinearMap‖₊ * K' : ℝ≥0) * (t.val : ℝ)) ≤ M := by
                apply Real.exp_le_exp.mpr
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast t.2.2) (NNReal.coe_nonneg _)
              have hbound : dist (F (zs k) t.val) (F z t.val) ≤ M * dist (zs k) z := by
                exact hl.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg)
              have hmul : M * dist (zs k) z < ε := by simpa only [mul_comm] using (lt_div_iff₀ hM).mp hk
              exact hbound.trans_lt hmul
            have hdeterministic : WeakJ1
                (fun J => ((empiricalLaw (P J)).map (fun x => x 0)).map F) (rho.map F) := by
              intro f hf hb hc
              have hcomp : Continuous (fun z => f (F z)) := by
                apply continuous_iff_seqContinuous.2
                intro zs z hzs
                exact hc (fun k => XF (zs k)) (XF z) (hFJ1 zs z hzs)
              have ht := hinit (fun z => f (F z)) hcomp (by
                obtain ⟨b, hb⟩ := hb
                exact ⟨b, fun z => hb (F z)⟩)
              simpa only [integral_map hFmeas.aemeasurable hf.aestronglyMeasurable] using ht
            have hemp_cadlag : ∀ J, ∀ x : RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)),
                RBMSensitivity.IsRCLL (fun t => empirical (x.1 t)) := by
              intro J x
              letI : DiscreteTopology (NetworkState J C (starRoutes J w)) := ⟨rfl⟩
              have hc : Continuous (fun a : NetworkState J C (starRoutes J w) => empirical a) := continuous_of_discreteTopology
              intro t
              obtain ⟨hr, l, hl⟩ := x.2 t
              exact ⟨(hc.tendsto (x.1 t)).comp hr, ⟨empirical l, (hc.tendsto l).comp hl⟩⟩
            have hsimp_closed : IsClosed (simplex C) := by
              change IsClosed ({z : Fin (C+1) → ℝ | ∀ n, 0 ≤ z n} ∩ {z | ∑ n, z n = 1})
              apply IsClosed.inter
              · simpa only [Set.setOf_forall] using isClosed_iInter
                  (fun n : Fin (C+1) => isClosed_le continuous_const (continuous_apply n))
              · exact isClosed_eq (by fun_prop) continuous_const
            have hsimp_compact : IsCompact (simplex C) := by
              apply (isCompact_closedBall (0 : Fin (C+1) → ℝ) 1).of_isClosed_subset hsimp_closed
              intro z hz
              rw [Metric.mem_closedBall, dist_zero_right]
              apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
              intro n
              simpa only [Real.norm_eq_abs, abs_of_nonneg (hcoordinate z hz n).1] using (hcoordinate z hz n).2
            have hstar_card : ∀ J, (starRoutes J w).card = Nat.choose J w := by
              intro J
              have heq : starRoutes J w = (Finset.univ : Finset (Fin J)).powersetCard w := by
                ext r
                simp only [starRoutes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
                  Finset.subset_univ, true_and]
                constructor
                · exact And.left
                · intro hr
                  exact ⟨hr, Finset.card_pos.mp (by omega)⟩
              rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            have hstar_containing : ∀ J, ∀ A : Finset (Fin J), ∀ j ∈ A,
                ((starRoutes J w).filter (fun r => r ⊆ A ∧ j ∈ r)).card =
                  Nat.choose (A.card-1) (w-1) := by
              intro J A j hj
              have heq : (starRoutes J w).filter (fun r => r ⊆ A ∧ j ∈ r) =
                  (A.powersetCard w).filter (fun r => {j} ⊆ r) := by
                ext r
                simp only [Finset.mem_filter, starRoutes, Finset.mem_univ, true_and,
                  Finset.mem_powersetCard, Finset.singleton_subset_iff]
                constructor
                · rintro ⟨⟨hr, _⟩, hsub, hjr⟩
                  exact ⟨⟨hsub, hr⟩, hjr⟩
                · rintro ⟨⟨hsub, hr⟩, hjr⟩
                  exact ⟨⟨hr, ⟨j, hjr⟩⟩, hsub, hjr⟩
              rw [heq, Finset.card_filter_powersetCard_subset _ _ _ (by simpa) (by simpa using hw)]
              simp
            have htesttube : ∀ f : (ℝ≥0 → (Fin (C+1) → ℝ)) → ℝ,
                (∀ (xs : ℕ → RBMSensitivity.Cadlag (Fin (C+1) → ℝ)) (x : RBMSensitivity.Cadlag (Fin (C+1) → ℝ)),
                  J1Converges xs x → Filter.Tendsto (fun k => f (xs k).1) Filter.atTop (nhds (f x.1))) →
                ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
                  ∀ z ∈ simplex C, ∀ x : RBMSensitivity.Cadlag (Fin (C+1) → ℝ),
                    (∀ t : ℝ≥0, t ≤ N → dist (x.1 t) (F z t) < δ) → |f x.1 - f (F z)| < ε := by
              intro f hc ε hε
              by_contra! hn
              have hex : ∀ n : ℕ, ∃ z ∈ simplex C, ∃ x : RBMSensitivity.Cadlag (Fin (C+1) → ℝ),
                  (∀ t : ℝ≥0, t ≤ (n+1 : ℕ) → dist (x.1 t) (F z t) < 1 / ((n : ℝ) + 1)) ∧
                  ε ≤ |f x.1 - f (F z)| := by
                intro n
                exact hn (n+1) (1 / ((n : ℝ)+1)) (by positivity)
              choose zs hzs xs hclose hbad using hex
              obtain ⟨z, hz, φ, hφ, hlim⟩ := hsimp_compact.tendsto_subseq hzs
              have hxs : J1Converges (fun k => xs (φ k)) (XF z) := by
                intro T hT _ η hη
                let M : ℝ := Real.exp ((‖B.symm.toContinuousLinearMap‖₊ * K' : ℝ≥0) * (T : ℝ))
                have hM : 0 < M := Real.exp_pos _
                obtain ⟨N, hN⟩ := exists_nat_gt (T : ℝ)
                have hinv : Filter.Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
                have heinv : ∀ᶠ k in Filter.atTop, 1 / ((φ k : ℝ) + 1) < η/2 :=
                  hinv.eventually (gt_mem_nhds (half_pos hη))
                have hedist : ∀ᶠ k in Filter.atTop, dist (zs (φ k)) z < η / (2*M) :=
                  hlim.eventually (Metric.ball_mem_nhds z (div_pos hη (mul_pos (by norm_num) hM)))
                filter_upwards [Filter.eventually_ge_atTop N, heinv, hedist] with k hk hki hkz
                refine ⟨OrderIso.refl _, ?_⟩
                intro t
                refine ⟨by simpa using hη, ?_⟩
                have htle : t.val ≤ (φ k + 1 : ℕ) := by
                  have hkφ : k ≤ φ k := hφ.id_le k
                  have hnk : (N : ℝ) ≤ k := by exact_mod_cast hk
                  have hkφr : (k : ℝ) ≤ φ k := by exact_mod_cast hkφ
                  have htr : (t.val : ℝ) ≤ T := by exact_mod_cast t.2.2
                  exact_mod_cast (show (t.val : ℝ) ≤ ((φ k + 1 : ℕ) : ℝ) by push_cast; linarith)
                have hfirst := hclose (φ k) t.val htle
                have hexp : Real.exp ((‖B.symm.toContinuousLinearMap‖₊ * K' : ℝ≥0) * (t.val : ℝ)) ≤ M := by
                  apply Real.exp_le_exp.mpr
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast t.2.2) (NNReal.coe_nonneg _)
                have hsecond : dist (F (zs (φ k)) t.val) (F z t.val) < η/2 := by
                  have hh := (hFlipschitz t.val).dist_le_mul (zs (φ k)) z
                  have hh' : dist (F (zs (φ k)) t.val) (F z t.val) ≤ M * dist (zs (φ k)) z :=
                    hh.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg)
                  have hmul : M * dist (zs (φ k)) z < η/2 := by
                    have hh := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hM)).mp hkz
                    nlinarith
                  exact hh'.trans_lt hmul
                change dist ((xs (φ k)).1 t.val) (F z t.val) < η
                exact lt_of_le_of_lt (dist_triangle _ (F (zs (φ k)) t.val) _)
                  (by linarith)
              have hxlim := hc (fun k => xs (φ k)) (XF z) hxs
              have hflim := hc (fun k => XF (zs (φ k))) (XF z) (hFJ1 (fun k => zs (φ k)) z hlim)
              have habslim : Filter.Tendsto (fun k => |f (xs (φ k)).1 - f (F (zs (φ k)))|) Filter.atTop (nhds 0) := by
                simpa only [sub_self, abs_zero] using (hxlim.sub hflim).abs
              obtain ⟨k, hk⟩ := (habslim.eventually (gt_mem_nhds hε)).exists
              exact (not_lt_of_ge (hbad (φ k))) hk
            have hsum_increment : ∀ J, ∀ a b : Finset (Fin J) → Fin (C+1), ∀ r : Finset (Fin J),
                (∀ u, (b u).val = (a u).val + if u = r then 1 else 0) → ∀ j : Fin J,
                (∑ u, if j ∈ u then (b u).val else 0) =
                  (∑ u, if j ∈ u then (a u).val else 0) + if j ∈ r then 1 else 0 := by
              intro J a b r hb j
              simp_rw [hb]
              have hh : ∀ u : Finset (Fin J),
                  (if j ∈ u then (a u).val + (if u = r then 1 else 0) else 0) =
                  (if j ∈ u then (a u).val else 0) + (if u = r then (if j ∈ r then 1 else 0) else 0) := by
                intro u
                by_cases hu : u = r
                · subst u; split_ifs <;> simp_all
                · simp only [if_neg hu, add_zero]
              simp_rw [hh, Finset.sum_add_distrib]
              simp
            have hcount_le_link : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ r : Finset (Fin J),
                ∀ j ∈ r, (a.1 r).val ≤ linkOccupancy a j := by
              intro J a r j hj
              have hh := Finset.single_le_sum
                (s := (Finset.univ : Finset (Finset (Fin J))))
                (f := fun u => if j ∈ u then (a.1 u).val else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
              simpa only [if_pos hj, linkOccupancy] using hh
            have hbirth_iff : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ r ∈ starRoutes J w,
                (∃ b : NetworkState J C (starRoutes J w),
                  ∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0) ↔
                ∀ j ∈ r, linkOccupancy a j < C := by
              intro J a r hr
              constructor
              · rintro ⟨b, hb⟩ j hj
                have hh := hsum_increment J a.1 b.1 r hb j
                change linkOccupancy b j = linkOccupancy a j + if j ∈ r then 1 else 0 at hh
                rw [if_pos hj] at hh
                have hcap := b.2.2 j
                change linkOccupancy b j ≤ C at hcap
                omega
              · intro hfree
                have hrne : r.Nonempty := (Finset.mem_filter.mp hr).2.2
                obtain ⟨j, hj⟩ := hrne
                have hrcount : (a.1 r).val < C := lt_of_le_of_lt (hcount_le_link J a r j hj) (hfree j hj)
                let braw : Finset (Fin J) → Fin (C+1) := fun u =>
                  ⟨(a.1 u).val + (if u = r then 1 else 0), by
                    by_cases hu : u = r
                    · subst u; simp only [ite_true, eq_self]; omega
                    · simp only [if_neg hu, add_zero]; exact (a.1 u).isLt⟩
                have hbraw : ∀ u, (braw u).val = (a.1 u).val + if u = r then 1 else 0 := fun _ => rfl
                have hinvalid : ∀ u, u ∉ starRoutes J w → (braw u).val = 0 := by
                  intro u hu
                  have hne : u ≠ r := by intro hh; subst u; exact hu hr
                  simpa only [braw, if_neg hne, add_zero] using a.2.1 u hu
                have hcapacity : ∀ j : Fin J, (∑ u, if j ∈ u then (braw u).val else 0) ≤ C := by
                  intro j
                  rw [hsum_increment J a.1 braw r hbraw j]
                  change linkOccupancy a j + (if j ∈ r then 1 else 0) ≤ C
                  by_cases hj : j ∈ r
                  · rw [if_pos hj]; exact Nat.succ_le_iff.mpr (hfree j hj)
                  · simpa only [if_neg hj, add_zero, linkOccupancy] using a.2.2 j
                exact ⟨⟨braw, hinvalid, hcapacity⟩, hbraw⟩
            have hdeath_exists : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ r : Finset (Fin J),
                0 < (a.1 r).val → ∃ b : NetworkState J C (starRoutes J w),
                  ∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0 := by
              intro J a r hr
              let braw : Finset (Fin J) → Fin (C+1) := fun u =>
                ⟨(a.1 u).val - (if u = r then 1 else 0), lt_of_le_of_lt (Nat.sub_le _ _) (a.1 u).isLt⟩
              have hbraw : ∀ u, (braw u).val = (a.1 u).val - if u = r then 1 else 0 := fun _ => rfl
              have hinvalid : ∀ u, u ∉ starRoutes J w → (braw u).val = 0 := by
                intro u hu
                simp only [braw, a.2.1 u hu, Nat.zero_sub]
              have hcapacity : ∀ j : Fin J, (∑ u, if j ∈ u then (braw u).val else 0) ≤ C := by
                intro j
                refine le_trans (Finset.sum_le_sum (fun u _ => ?_)) (a.2.2 j)
                split_ifs <;> first | exact Nat.sub_le _ _ | exact le_rfl
              exact ⟨⟨braw, hinvalid, hcapacity⟩, hbraw⟩
            have hcum_empirical : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ n : Fin (C+1),
                A (empirical a) n = ((Finset.univ.filter (fun j : Fin J => linkOccupancy a j ≤ n.val)).card : ℝ) / J := by
              intro J a n
              let occ : Fin J → Fin (C+1) := fun j => ⟨linkOccupancy a j, Nat.lt_succ_iff.mpr (a.2.2 j)⟩
              have hcard : (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val),
                  (Finset.univ.filter (fun j : Fin J => linkOccupancy a j = m.val)).card) =
                  (Finset.univ.filter (fun j : Fin J => linkOccupancy a j ≤ n.val)).card := by
                have hh := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin J))
                  (Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val)) occ
                simpa only [Finset.mem_filter, Finset.mem_univ, true_and, occ, Fin.ext_iff, Finset.sum_const_zero, Finset.filter_true, Finset.card_univ, Fintype.card_fin] using hh
              change (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ n.val),
                ((Finset.univ.filter (fun j : Fin J => linkOccupancy a j = m.val)).card : ℝ) / J) = _
              rw [← Finset.sum_div, ← Nat.cast_sum, hcard]
            have hcum_increment : ∀ J, ∀ a b : NetworkState J C (starRoutes J w), ∀ r : Finset (Fin J),
                (∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0) → ∀ n : Fin (C+1),
                A (empirical b) n - A (empirical a) n =
                  -((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) / J := by
              intro J a b r hb n
              have hlink : ∀ j, linkOccupancy b j = linkOccupancy a j + if j ∈ r then 1 else 0 :=
                hsum_increment J a.1 b.1 r hb
              have hpoint : ∀ j : Fin J,
                  (if linkOccupancy b j ≤ n.val then 1 else 0) +
                    (if j ∈ r ∧ linkOccupancy a j = n.val then 1 else 0) =
                      (if linkOccupancy a j ≤ n.val then 1 else 0 : ℕ) := by
                intro j
                have hh := hlink j
                by_cases hj : j ∈ r
                · rw [if_pos hj] at hh
                  simp only [hj, true_and]
                  split_ifs <;> omega
                · simp only [if_neg hj, add_zero] at hh
                  simp only [hj, false_and, ite_false, add_zero, hh]
              have hcards : (Finset.univ.filter (fun j : Fin J => linkOccupancy b j ≤ n.val)).card +
                  (r.filter (fun j => linkOccupancy a j = n.val)).card =
                  (Finset.univ.filter (fun j : Fin J => linkOccupancy a j ≤ n.val)).card := by
                have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hpoint j)
                have hfilter : r ∩ Finset.univ.filter (fun j => linkOccupancy a j = n.val) =
                    r.filter (fun j => linkOccupancy a j = n.val) := by ext j; simp
                simpa [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_and, Finset.filter_mem_eq_inter,
                  hfilter] using hh
              rw [hcum_empirical, hcum_empirical, ← sub_div]
              congr 1
              have hh : ((Finset.univ.filter (fun j : Fin J => linkOccupancy b j ≤ n.val)).card : ℝ) +
                  (r.filter (fun j => linkOccupancy a j = n.val)).card =
                  (Finset.univ.filter (fun j : Fin J => linkOccupancy a j ≤ n.val)).card := by exact_mod_cast hcards
              linarith
            have hcum_decrement : ∀ J, ∀ a b : NetworkState J C (starRoutes J w), ∀ r : Finset (Fin J),
                0 < (a.1 r).val →
                (∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0) → ∀ n : Fin (C+1),
                A (empirical b) n - A (empirical a) n =
                  ((r.filter (fun j => linkOccupancy a j = n.val + 1)).card : ℝ) / J := by
              intro J a b r hr hb n
              have hrev : ∀ u, (a.1 u).val = (b.1 u).val + if u = r then 1 else 0 := by
                intro u
                rw [hb u]
                by_cases hu : u = r
                · subst u; simp only [ite_true, eq_self]; omega
                · simp only [if_neg hu, Nat.sub_zero, add_zero]
              have hlink := hsum_increment J b.1 a.1 r hrev
              have hfilter : r.filter (fun j => linkOccupancy b j = n.val) =
                  r.filter (fun j => linkOccupancy a j = n.val + 1) := by
                ext j
                simp only [Finset.mem_filter]
                by_cases hj : j ∈ r
                · have hh := hlink j
                  change linkOccupancy a j = linkOccupancy b j + if j ∈ r then 1 else 0 at hh
                  rw [if_pos hj] at hh
                  simp only [hj, true_and]
                  omega
                · simp only [hj, false_and]
              have hh := hcum_increment J b a r hrev n
              rw [hfilter] at hh
              rw [neg_div] at hh
              linarith
            have hbirth_action : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ r ∈ starRoutes J w,
                ∀ n : Fin (C+1),
                (∑ b : NetworkState J C (starRoutes J w),
                  (if ∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0 then starArrival J C w lam a r else 0) *
                    (A (empirical b) n - A (empirical a) n)) =
                  if ∀ j ∈ r, linkOccupancy a j < C then
                    -(starArrival J C w lam a r) * ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) / J
                  else 0 := by
              intro J a r hr n
              by_cases hfree : ∀ j ∈ r, linkOccupancy a j < C
              · rw [if_pos hfree]
                obtain ⟨b₀, hb₀⟩ := (hbirth_iff J a r hr).2 hfree
                have hiff : ∀ b : NetworkState J C (starRoutes J w),
                    (∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0) ↔ b = b₀ := by
                  intro b
                  constructor
                  · intro hb
                    apply Subtype.ext
                    funext u
                    apply Fin.ext
                    exact (hb u).trans (hb₀ u).symm
                  · rintro rfl; exact hb₀
                simp_rw [hiff]
                simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                rw [hcum_increment J a b₀ r hb₀ n]
                ring
              · rw [if_neg hfree]
                have hn : ∀ b : NetworkState J C (starRoutes J w),
                    ¬ ∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0 := by
                  intro b hb
                  exact hfree ((hbirth_iff J a r hr).1 ⟨b, hb⟩)
                simp only [hn, ite_false, zero_mul, Finset.sum_const_zero]
            have hdeath_action : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ r : Finset (Fin J),
                ∀ n : Fin (C+1),
                (∑ b : NetworkState J C (starRoutes J w),
                  (if 0 < (a.1 r).val ∧ ∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0
                    then ((a.1 r).val : ℝ) else 0) * (A (empirical b) n - A (empirical a) n)) =
                  ((a.1 r).val : ℝ) * ((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ) / J := by
              intro J a r n
              by_cases hr : 0 < (a.1 r).val
              · obtain ⟨b₀, hb₀⟩ := hdeath_exists J a r hr
                have hiff : ∀ b : NetworkState J C (starRoutes J w),
                    (0 < (a.1 r).val ∧ ∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0) ↔ b = b₀ := by
                  intro b
                  constructor
                  · intro hb
                    apply Subtype.ext
                    funext u
                    apply Fin.ext
                    exact (hb.2 u).trans (hb₀ u).symm
                  · rintro rfl; exact ⟨hr, hb₀⟩
                simp_rw [hiff]
                simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                rw [hcum_decrement J a b₀ r hr hb₀ n]
                ring
              · have har : (a.1 r).val = 0 := by omega
                simp [har]
            have hgenerator_drift_routes : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ n : Fin (C+1),
                (∑ b, networkGenerator (starArrival J C w lam) a b *
                  (A (empirical b) n - A (empirical a) n)) =
                ∑ r ∈ starRoutes J w,
                  ((if ∀ j ∈ r, linkOccupancy a j < C then
                    -(starArrival J C w lam a r) * ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) / J else 0) +
                  ((a.1 r).val : ℝ) * ((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ) / J) := by
              intro J a n
              let q := fun (r : Finset (Fin J)) (b : NetworkState J C (starRoutes J w)) =>
                (if ∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0 then starArrival J C w lam a r else 0) +
                (if 0 < (a.1 r).val ∧ ∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0 then ((a.1 r).val : ℝ) else 0)
              change (∑ b, (if a = b then -(∑ c, if c = a then 0 else ∑ r ∈ starRoutes J w, q r c)
                else ∑ r ∈ starRoutes J w, q r b) * (A (empirical b) n - A (empirical a) n)) = _
              trans (∑ b, (∑ r ∈ starRoutes J w, q r b) * (A (empirical b) n - A (empirical a) n))
              · apply Finset.sum_congr rfl
                intro b _
                by_cases hab : a = b
                · subst b; simp
                · rw [if_neg hab]
              · simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro r hr
                dsimp only [q]
                simp_rw [add_mul]
                rw [Finset.sum_add_distrib, hbirth_action J a r hr n, hdeath_action J a r n]
            have hbirth_sq_action : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ r ∈ starRoutes J w,
                ∀ n : Fin (C+1),
                (∑ b : NetworkState J C (starRoutes J w),
                  (if ∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0 then starArrival J C w lam a r else 0) *
                    (A (empirical b) n - A (empirical a) n)^2) =
                  if ∀ j ∈ r, linkOccupancy a j < C then
                    starArrival J C w lam a r * (((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) / J)^2
                  else 0 := by
              intro J a r hr n
              by_cases hfree : ∀ j ∈ r, linkOccupancy a j < C
              · rw [if_pos hfree]
                obtain ⟨b₀, hb₀⟩ := (hbirth_iff J a r hr).2 hfree
                have hiff : ∀ b : NetworkState J C (starRoutes J w),
                    (∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0) ↔ b = b₀ := by
                  intro b
                  constructor
                  · intro hb
                    apply Subtype.ext
                    funext u
                    apply Fin.ext
                    exact (hb u).trans (hb₀ u).symm
                  · rintro rfl; exact hb₀
                simp_rw [hiff]
                simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                rw [hcum_increment J a b₀ r hb₀ n]
                ring
              · rw [if_neg hfree]
                have hn : ∀ b : NetworkState J C (starRoutes J w),
                    ¬ ∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0 := by
                  intro b hb
                  exact hfree ((hbirth_iff J a r hr).1 ⟨b, hb⟩)
                simp only [hn, ite_false, zero_mul, Finset.sum_const_zero]
            have hdeath_sq_action : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ r : Finset (Fin J),
                ∀ n : Fin (C+1),
                (∑ b : NetworkState J C (starRoutes J w),
                  (if 0 < (a.1 r).val ∧ ∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0
                    then ((a.1 r).val : ℝ) else 0) * (A (empirical b) n - A (empirical a) n)^2) =
                  ((a.1 r).val : ℝ) * (((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ) / J)^2 := by
              intro J a r n
              by_cases hr : 0 < (a.1 r).val
              · obtain ⟨b₀, hb₀⟩ := hdeath_exists J a r hr
                have hiff : ∀ b : NetworkState J C (starRoutes J w),
                    (0 < (a.1 r).val ∧ ∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0) ↔ b = b₀ := by
                  intro b
                  constructor
                  · intro hb
                    apply Subtype.ext
                    funext u
                    apply Fin.ext
                    exact (hb.2 u).trans (hb₀ u).symm
                  · rintro rfl; exact ⟨hr, hb₀⟩
                simp_rw [hiff]
                simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                rw [hcum_decrement J a b₀ r hr hb₀ n]
              · have har : (a.1 r).val = 0 := by omega
                simp [har]
            have hgenerator_sq_routes : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ n : Fin (C+1),
                (∑ b, networkGenerator (starArrival J C w lam) a b *
                  (A (empirical b) n - A (empirical a) n)^2) =
                ∑ r ∈ starRoutes J w,
                  ((if ∀ j ∈ r, linkOccupancy a j < C then
                    starArrival J C w lam a r * (((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) / J)^2 else 0) +
                  ((a.1 r).val : ℝ) * (((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ) / J)^2) := by
              intro J a n
              let q := fun (r : Finset (Fin J)) (b : NetworkState J C (starRoutes J w)) =>
                (if ∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0 then starArrival J C w lam a r else 0) +
                (if 0 < (a.1 r).val ∧ ∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0 then ((a.1 r).val : ℝ) else 0)
              change (∑ b, (if a = b then -(∑ c, if c = a then 0 else ∑ r ∈ starRoutes J w, q r c)
                else ∑ r ∈ starRoutes J w, q r b) * (A (empirical b) n - A (empirical a) n)^2) = _
              trans (∑ b, (∑ r ∈ starRoutes J w, q r b) * (A (empirical b) n - A (empirical a) n)^2)
              · apply Finset.sum_congr rfl
                intro b _
                by_cases hab : a = b
                · subst b; simp
                · rw [if_neg hab]
              · simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro r hr
                dsimp only [q]
                simp_rw [add_mul]
                rw [Finset.sum_add_distrib, hbirth_sq_action J a r hr n, hdeath_sq_action J a r n]
            have hweighted_route_count : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ (p : Fin J → Prop) [DecidablePred p],
                (∑ r ∈ starRoutes J w, (a.1 r).val * (r.filter p).card) =
                  ∑ j ∈ Finset.univ.filter p, linkOccupancy a j := by
              intro J a p _
              have hinner : ∀ r : Finset (Fin J), (a.1 r).val * (r.filter p).card =
                  ∑ j : Fin J, if j ∈ r ∧ p j then (a.1 r).val else 0 := by
                intro r
                calc
                  (a.1 r).val * (r.filter p).card = ∑ j ∈ r.filter p, (a.1 r).val := by simp [mul_comm]
                  _ = ∑ j ∈ Finset.univ.filter (fun j => j ∈ r ∧ p j), (a.1 r).val := by
                    congr 1
                    ext j
                    simp
                  _ = _ := by rw [Finset.sum_filter]
              simp_rw [hinner]
              rw [Finset.sum_comm, Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro j _
              by_cases hpj : p j
              · simp only [hpj, and_true, ite_true]
                change (∑ r ∈ starRoutes J w, if j ∈ r then (a.1 r).val else 0) =
                  ∑ r, if j ∈ r then (a.1 r).val else 0
                apply Finset.sum_subset (Finset.subset_univ _)
                intro r _ hr
                rw [a.2.1 r hr]
                simp
              · simp only [hpj, and_false, ite_false, Finset.sum_const_zero]
            have hdeath_count : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ n : Fin C,
                (∑ r ∈ starRoutes J w, (a.1 r).val * (r.filter (fun j => linkOccupancy a j = n.val+1)).card) =
                  (n.val+1) * (Finset.univ.filter (fun j => linkOccupancy a j = n.val+1)).card := by
              intro J a n
              have hh := hweighted_route_count J a (fun j => linkOccupancy a j = n.val+1)
              simp only [Finset.filter_congr_decidable, Finset.sum_filter] at hh ⊢
              rw [hh]
              calc
                (∑ j : Fin J, if linkOccupancy a j = n.val+1 then linkOccupancy a j else 0) =
                    ∑ j : Fin J, if linkOccupancy a j = n.val+1 then (n.val+1) else 0 := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  split_ifs with hjn
                  · exact hjn
                  · rfl
                _ = _ := by simp [← Finset.sum_filter, mul_comm]
            have hbirth_count : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ n : Fin C,
                (∑ r ∈ starRoutes J w,
                  if ∀ j ∈ r, linkOccupancy a j < C then (r.filter (fun j => linkOccupancy a j = n.val)).card else 0) =
                  (Finset.univ.filter (fun j => linkOccupancy a j = n.val)).card *
                    Nat.choose ((Finset.univ.filter (fun j => linkOccupancy a j < C)).card - 1) (w-1) := by
              intro J a n
              let rs : Finset (Finset (Fin J)) := (starRoutes J w).filter (fun r => ∀ j ∈ r, linkOccupancy a j < C)
              let T : Finset (Fin J) := Finset.univ.filter (fun j => linkOccupancy a j = n.val)
              let U : Finset (Fin J) := Finset.univ.filter (fun j => linkOccupancy a j < C)
              have hrsub : ∀ r : Finset (Fin J), (∀ j ∈ r, linkOccupancy a j < C) ↔ r ⊆ U := by
                intro r
                simp only [U, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
              have hleft : (∑ r ∈ starRoutes J w,
                  if ∀ j ∈ r, linkOccupancy a j < C then (r.filter (fun j => linkOccupancy a j = n.val)).card else 0) =
                  ∑ r ∈ rs, (T.bipartiteAbove (fun r j => j ∈ r) r).card := by
                rw [show rs = (starRoutes J w).filter (fun r => ∀ j ∈ r, linkOccupancy a j < C) from rfl, Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro r _
                congr 1
                congr 1
                ext j
                simp [Finset.bipartiteAbove, T, and_comm]
              rw [hleft, Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
              have hinner : ∀ j ∈ T, (rs.bipartiteBelow (fun r j => j ∈ r) j).card = Nat.choose (U.card-1) (w-1) := by
                intro j hj
                have hjU : j ∈ U := by
                  have hjn := (Finset.mem_filter.mp hj).2
                  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [hjn]
                  exact n.isLt
                have heq : rs.bipartiteBelow (fun r j => j ∈ r) j =
                    (starRoutes J w).filter (fun r => r ⊆ U ∧ j ∈ r) := by
                  ext r
                  simp only [Finset.bipartiteBelow, rs, Finset.mem_filter, hrsub, and_assoc]
                rw [heq]
                exact hstar_containing J U j hjU
              rw [Finset.sum_congr rfl hinner]
              simp [T, U]
            have hgenerator_drift : ∀ J, ∀ a : NetworkState J C (starRoutes J w), ∀ n : Fin C,
                (∑ b, networkGenerator (starArrival J C w lam) a b *
                  (A (empirical b) n.castSucc - A (empirical a) n.castSucc)) =
                  ((n.val+1 : ℕ) : ℝ) * empirical a n.succ -
                  (lam * (Nat.choose ((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card - 1) (w-1) : ℝ) /
                    (Nat.choose (J-1) (w-1) : ℝ)) * empirical a n.castSucc := by
              intro J a n
              let R : ℝ := -(lam / (Nat.choose (J-1) (w-1) : ℝ)) / J
              have hb : ∀ r : Finset (Fin J),
                  (if ∀ j ∈ r, linkOccupancy a j < C then
                    -(starArrival J C w lam a r) * ((r.filter (fun j => linkOccupancy a j = n.castSucc.val)).card : ℝ) / J else 0) =
                  R * (if ∀ j ∈ r, linkOccupancy a j < C then ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) else 0) := by
                intro r
                split_ifs <;> dsimp [R, starArrival] <;> ring
              have hbc : (∑ r ∈ starRoutes J w,
                  if ∀ j ∈ r, linkOccupancy a j < C then ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) else 0) =
                  ((Finset.univ.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) *
                    (Nat.choose ((Finset.univ.filter (fun j => linkOccupancy a j < C)).card - 1) (w-1) : ℝ) := by
                exact_mod_cast hbirth_count J a n
              have hdc : (∑ r ∈ starRoutes J w,
                  ((a.1 r).val : ℝ) * ((r.filter (fun j => linkOccupancy a j = n.castSucc.val+1)).card : ℝ)) =
                  ((n.val+1 : ℕ) : ℝ) * ((Finset.univ.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ) := by
                exact_mod_cast hdeath_count J a n
              rw [hgenerator_drift_routes J a n.castSucc, Finset.sum_add_distrib]
              simp_rw [hb]
              rw [← Finset.mul_sum, hbc, ← Finset.sum_div, hdc]
              dsimp [R, empirical]
              push_cast
              ring
            have hgenerator_noise : ∀ J, max 1 w ≤ J →
                ∀ a : NetworkState J C (starRoutes J w), ∀ n : Fin C,
                (∑ b, networkGenerator (starArrival J C w lam) a b *
                  (A (empirical b) n.castSucc - A (empirical a) n.castSucc)^2) ≤
                  (w : ℝ) * (lam + C) / J := by
              intro J hJ a n
              have hJpos : 0 < J := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hJ)
              have hJr : (0 : ℝ) < J := by exact_mod_cast hJpos
              have hden : (0 : ℝ) < ((J-1).choose (w-1) : ℝ) := by
                exact_mod_cast (Nat.choose_pos (show w-1 ≤ J-1 by have := (le_max_right 1 w).trans hJ; omega))
              have hU : (Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card ≤ J := by
                simpa using Finset.card_le_card (Finset.filter_subset (fun j : Fin J => linkOccupancy a j < C) Finset.univ)
              have hratio : (0 : ℝ) ≤ (((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card-1).choose (w-1) : ℝ) /
                    ((J-1).choose (w-1) : ℝ) ∧
                  (((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card-1).choose (w-1) : ℝ) /
                    ((J-1).choose (w-1) : ℝ) ≤ 1 := by
                refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).2 ?_⟩
                exact_mod_cast (Nat.choose_le_choose (w-1) (Nat.sub_le_sub_right hU 1))
              have hcard : ∀ r ∈ starRoutes J w, ∀ (p : Fin J → Prop) [DecidablePred p],
                  ((r.filter p).card : ℝ) / J ≤ (w : ℝ) / J := by
                intro r hr p _
                apply div_le_div_of_nonneg_right _ hJr.le
                have hrw := (Finset.mem_filter.mp hr).2.1
                exact_mod_cast (show (r.filter p).card ≤ w by rw [← hrw]; exact Finset.card_filter_le _ _)
              have hpoint : ∀ r ∈ starRoutes J w,
                  (if ∀ j ∈ r, linkOccupancy a j < C then
                      starArrival J C w lam a r * (((r.filter (fun j => linkOccupancy a j = n.castSucc.val)).card : ℝ)/J)^2 else 0) +
                    ((a.1 r).val : ℝ) * (((r.filter (fun j => linkOccupancy a j = n.castSucc.val+1)).card : ℝ)/J)^2 ≤
                  ((w : ℝ)/J) *
                    ((if ∀ j ∈ r, linkOccupancy a j < C then
                        starArrival J C w lam a r * ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ)/J else 0) +
                      ((a.1 r).val : ℝ) * ((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ)/J) := by
                intro r hr
                have hbirth : 0 ≤ starArrival J C w lam a r := div_nonneg hlam hden.le
                have hcb := hcard r hr (fun j => linkOccupancy a j = n.val)
                have hcd := hcard r hr (fun j => linkOccupancy a j = n.val+1)
                have hnb : 0 ≤ ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) / J := div_nonneg (Nat.cast_nonneg _) hJr.le
                have hnd : 0 ≤ ((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ) / J := div_nonneg (Nat.cast_nonneg _) hJr.le
                have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcb hnb) hbirth
                have hd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcd hnd) (Nat.cast_nonneg (a.1 r).val : (0 : ℝ) ≤ _)
                by_cases hf : ∀ j ∈ r, linkOccupancy a j < C
                · simp only [if_pos hf, Fin.val_castSucc]
                  convert! add_le_add hb hd using 1 <;> ring
                · simp only [if_neg hf, zero_add, Fin.val_castSucc]
                  convert! hd using 1 <;> ring
              have hbflow : (∑ r ∈ starRoutes J w,
                  if ∀ j ∈ r, linkOccupancy a j < C then
                    starArrival J C w lam a r * ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ)/J else 0) =
                  lam * ((((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card-1).choose (w-1) : ℝ) /
                    ((J-1).choose (w-1) : ℝ)) * empirical a n.castSucc := by
                let R : ℝ := (lam / ((J-1).choose (w-1) : ℝ)) / J
                have hp : ∀ r : Finset (Fin J),
                    (if ∀ j ∈ r, linkOccupancy a j < C then
                      starArrival J C w lam a r * ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ)/J else 0) =
                    R * (if ∀ j ∈ r, linkOccupancy a j < C then ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) else 0) := by
                  intro r
                  split_ifs <;> dsimp [R, starArrival] <;> ring
                simp_rw [hp]
                rw [← Finset.mul_sum]
                have hc : (∑ r ∈ starRoutes J w,
                    if ∀ j ∈ r, linkOccupancy a j < C then ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ) else 0) =
                    ((Finset.univ.filter (fun j : Fin J => linkOccupancy a j = n.val)).card : ℝ) *
                      (((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card-1).choose (w-1) : ℝ) := by
                  exact_mod_cast hbirth_count J a n
                rw [hc]
                dsimp [R, empirical]
                ring
              have hdflow : (∑ r ∈ starRoutes J w,
                  ((a.1 r).val : ℝ) * ((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ)/J) =
                  ((n.val+1 : ℕ) : ℝ) * empirical a n.succ := by
                rw [← Finset.sum_div]
                have hc : (∑ r ∈ starRoutes J w,
                    ((a.1 r).val : ℝ) * ((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ)) =
                    ((n.val+1 : ℕ) : ℝ) * ((Finset.univ.filter (fun j : Fin J => linkOccupancy a j = n.val+1)).card : ℝ) := by
                  exact_mod_cast hdeath_count J a n
                rw [hc]
                dsimp [empirical]
                ring
              have hbflow_le : (∑ r ∈ starRoutes J w,
                  if ∀ j ∈ r, linkOccupancy a j < C then
                    starArrival J C w lam a r * ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ)/J else 0) ≤ lam := by
                rw [hbflow]
                have hc := hcoordinate (empirical a) (hemp_simplex J hJpos a) n.castSucc
                calc
                  _ ≤ lam * ((((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card-1).choose (w-1) : ℝ) /
                      ((J-1).choose (w-1) : ℝ)) :=
                    mul_le_of_le_one_right (mul_nonneg hlam hratio.1) hc.2
                  _ ≤ lam := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio.2 hlam
              have hdflow_le : (∑ r ∈ starRoutes J w,
                  ((a.1 r).val : ℝ) * ((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ)/J) ≤ C := by
                rw [hdflow]
                have hc := hcoordinate (empirical a) (hemp_simplex J hJpos a) n.succ
                have hn : ((n.val+1 : ℕ) : ℝ) ≤ C := by exact_mod_cast n.isLt
                exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hc.2).trans hn
              rw [hgenerator_sq_routes]
              calc
                _ ≤ ∑ r ∈ starRoutes J w, ((w : ℝ)/J) *
                    ((if ∀ j ∈ r, linkOccupancy a j < C then
                        starArrival J C w lam a r * ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ)/J else 0) +
                      ((a.1 r).val : ℝ) * ((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ)/J) :=
                  Finset.sum_le_sum hpoint
                _ = ((w : ℝ)/J) * ((∑ r ∈ starRoutes J w,
                    if ∀ j ∈ r, linkOccupancy a j < C then
                      starArrival J C w lam a r * ((r.filter (fun j => linkOccupancy a j = n.val)).card : ℝ)/J else 0) +
                    ∑ r ∈ starRoutes J w, ((a.1 r).val : ℝ) * ((r.filter (fun j => linkOccupancy a j = n.val+1)).card : ℝ)/J) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib]
                _ ≤ ((w : ℝ)/J) * (lam+C) :=
                  mul_le_mul_of_nonneg_left (add_le_add hbflow_le hdflow_le) (div_nonneg (Nat.cast_nonneg _) hJr.le)
                _ = _ := by ring
            have hsub_limit : ∀ (T U : ℕ → ℕ) (q : ℝ) (d : ℕ),
                Filter.Tendsto T Filter.atTop Filter.atTop →
                Filter.Tendsto (fun J => (U J : ℝ) / T J) Filter.atTop (nhds q) →
                Filter.Tendsto (fun J => ((U J - d : ℕ) : ℝ) / T J) Filter.atTop (nhds q) := by
              intro T U q d hT hU
              have hd : Filter.Tendsto (fun J : ℕ => (d : ℝ) / T J) Filter.atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hT)
              have hdiff : Filter.Tendsto (fun J => (U J : ℝ) / T J - ((U J - d : ℕ) : ℝ) / T J)
                  Filter.atTop (nhds 0) := by
                apply squeeze_zero (fun J => ?_) (fun J => ?_) hd
                · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (U J) d) (Nat.cast_nonneg (T J)))
                · rw [← sub_div]
                  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (T J))
                  have hh : U J ≤ U J - d + d := by omega
                  have hhreal : (U J : ℝ) ≤ (U J - d : ℕ) + (d : ℝ) := by exact_mod_cast hh
                  linarith
              simpa only [sub_sub_cancel, sub_zero] using hU.sub hdiff
            have hdesc_limit : ∀ k : ℕ, ∀ (T U : ℕ → ℕ) (q : ℝ),
                Filter.Tendsto T Filter.atTop Filter.atTop →
                Filter.Tendsto (fun J => (U J : ℝ) / T J) Filter.atTop (nhds q) →
                Filter.Tendsto (fun J => ((U J).descFactorial k : ℝ) / (T J : ℝ)^k) Filter.atTop (nhds (q^k)) := by
              intro k
              induction k with
              | zero => intro T U q hT hU; simpa using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1))
              | succ k ih =>
                intro T U q hT hU
                have ht := (hsub_limit T U q k hT hU).mul (ih T U q hT hU)
                simpa only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', mul_div_mul_comm] using ht
            have hchoose_limit : ∀ (k : ℕ) (T U : ℕ → ℕ) (q : ℝ),
                Filter.Tendsto T Filter.atTop Filter.atTop →
                Filter.Tendsto (fun J => (U J : ℝ) / T J) Filter.atTop (nhds q) →
                Filter.Tendsto (fun J => ((U J - 1).choose k : ℝ) / ((T J-1).choose k : ℝ)) Filter.atTop (nhds (q^k)) := by
              intro k T U q hT hU
              have hden : Filter.Tendsto (fun J : ℕ => ((T J-1).descFactorial k : ℝ) / (T J : ℝ)^k)
                  Filter.atTop (nhds (1 : ℝ)) := by
                simpa using hdesc_limit k T (fun J => T J-1) 1 hT (hsub_limit T T 1 1 hT
                  (by
                    apply Filter.Tendsto.congr' _ tendsto_const_nhds
                    filter_upwards [hT.eventually (Filter.eventually_gt_atTop 0)] with J hJ
                    exact (div_self (by exact_mod_cast (ne_of_gt hJ) : (T J : ℝ) ≠ 0)).symm))
              have hnum := hdesc_limit k T (fun J => U J-1) q hT (hsub_limit T U q 1 hT hU)
              have ht := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
              simp only [div_one] at ht
              apply Filter.Tendsto.congr' _ ht
              filter_upwards [hT.eventually (Filter.eventually_gt_atTop 0)] with J hJ
              have hj : (T J : ℝ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (ne_of_gt hJ))
              dsimp only [Pi.div_apply]
              rw [div_div_div_cancel_right₀ hj]
              simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
              exact (mul_div_mul_left _ _ (by positivity : (k.factorial : ℝ) ≠ 0))
            have huniform : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in Filter.atTop,
                ∀ U : ℕ, U ≤ J → |((U-1).choose k : ℝ) / ((J-1).choose k : ℝ) - ((U : ℝ)/J)^k| < ε := by
              intro k ε hε
              by_contra h
              have hex : ∀ n : ℕ, ∃ J : ℕ, n+1 ≤ J ∧ ∃ U : ℕ, U ≤ J ∧
                  ε ≤ |((U-1).choose k : ℝ) / ((J-1).choose k : ℝ) - ((U : ℝ)/J)^k| := by
                intro n
                by_contra! hn
                apply h
                filter_upwards [Filter.eventually_ge_atTop (n+1)] with J hJ
                intro U hU
                exact hn J hJ U hU
              choose T hT U hU hbad using hex
              have hTtop : Filter.Tendsto T Filter.atTop Filter.atTop := Filter.tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hT n)) Filter.tendsto_id
              have hTpos : ∀ n, (0 : ℝ) < T n := fun n => by exact_mod_cast (show 0 < T n by have := hT n; omega)
              have hrange : ∀ n, (U n : ℝ) / T n ∈ Set.Icc (0 : ℝ) 1 := by
                intro n
                exact ⟨div_nonneg (Nat.cast_nonneg _) (hTpos n).le,
                  (div_le_one (hTpos n)).2 (by exact_mod_cast hU n)⟩
              obtain ⟨q, hq, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hrange
              have hl := hchoose_limit k (fun n => T (φ n)) (fun n => U (φ n)) q
                (hTtop.comp hφ.tendsto_atTop) hlim
              have herr : Filter.Tendsto (fun n => |((U (φ n)-1).choose k : ℝ) / ((T (φ n)-1).choose k : ℝ) -
                  ((U (φ n) : ℝ)/T (φ n))^k|) Filter.atTop (nhds 0) := by
                simpa only [Function.comp_apply, sub_self, abs_zero] using (hl.sub (hlim.pow k)).abs
              obtain ⟨n, hn⟩ := (herr.eventually (gt_mem_nhds hε)).exists
              exact (not_lt_of_ge (hbad (φ n))) hn
            have hfree_fraction : ∀ J, 0 < J → ∀ a : NetworkState J C (starRoutes J w),
                ((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card : ℝ) / J =
                  1 - empirical a (Fin.last C) := by
              intro J hJ a
              have hnot : (Finset.univ.filter (fun j : Fin J => ¬linkOccupancy a j < C)) =
                  Finset.univ.filter (fun j : Fin J => linkOccupancy a j = C) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hh := a.2.2 j
                change linkOccupancy a j ≤ C at hh
                omega
              have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin J)))
                (p := fun j => linkOccupancy a j < C)
              rw [hnot, Finset.card_univ, Fintype.card_fin] at hc
              have hcr : ((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card : ℝ) +
                  ((Finset.univ.filter (fun j : Fin J => linkOccupancy a j = C)).card : ℝ) = J := by exact_mod_cast hc
              have hJr : (J : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hJ
              dsimp [empirical]
              rw [eq_sub_iff_add_eq, ← add_div, hcr, div_self hJr]
            have hgenerator_drift_uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ J in Filter.atTop,
                ∀ a : NetworkState J C (starRoutes J w), ∀ n : Fin C,
                |(∑ b, networkGenerator (starArrival J C w lam) a b *
                  (A (empirical b) n.castSucc - A (empirical a) n.castSucc)) -
                  V (empirical a) n.castSucc| < ε := by
              intro ε hε
              have hlp : 0 < lam + 1 := by linarith
              filter_upwards [huniform (w-1) (ε/(lam+1)) (div_pos hε hlp),
                Filter.eventually_gt_atTop 0] with J hJ hJpos
              intro a n
              rw [hgenerator_drift]
              have hc := hJ (Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card
                (by simpa using Finset.card_le_card (Finset.filter_subset (fun j : Fin J => linkOccupancy a j < C) Finset.univ))
              rw [hfree_fraction J hJpos a] at hc
              have he := hcoordinate (empirical a) (hemp_simplex J hJpos a) n.castSucc
              have hv : V (empirical a) n.castSucc =
                  ((n.val+1 : ℕ) : ℝ) * empirical a n.succ -
                    lam * (1 - empirical a (Fin.last C))^(w-1) * empirical a n.castSucc := by
                simp [V, starBirth, n.isLt]
                left
                congr 1
              rw [hv]
              have heq : ((n.val+1 : ℕ) : ℝ) * empirical a n.succ -
                  (lam * (((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card - 1).choose (w-1) : ℝ) /
                    ((J-1).choose (w-1) : ℝ)) * empirical a n.castSucc -
                  (((n.val+1 : ℕ) : ℝ) * empirical a n.succ -
                    lam * (1 - empirical a (Fin.last C))^(w-1) * empirical a n.castSucc) =
                  -(lam * empirical a n.castSucc) *
                    ((((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card - 1).choose (w-1) : ℝ) /
                      ((J-1).choose (w-1) : ℝ) - (1 - empirical a (Fin.last C))^(w-1)) := by ring
              rw [heq, abs_mul, abs_neg, abs_mul, abs_of_nonneg hlam, abs_of_nonneg he.1]
              have hb : lam * empirical a n.castSucc ≤ lam + 1 := by nlinarith
              calc
                _ ≤ (lam+1) * |(((Finset.univ.filter (fun j : Fin J => linkOccupancy a j < C)).card - 1).choose (w-1) : ℝ) /
                      ((J-1).choose (w-1) : ℝ) - (1 - empirical a (Fin.last C))^(w-1)| :=
                  mul_le_mul_of_nonneg_right hb (abs_nonneg _)
                _ < (lam+1) * (ε / (lam+1)) := mul_lt_mul_of_pos_left hc hlp
                _ = ε := mul_div_cancel₀ _ (ne_of_gt hlp)
            have hgenerator_nonneg : ∀ J, ∀ a b : NetworkState J C (starRoutes J w), a ≠ b →
                0 ≤ networkGenerator (starArrival J C w lam) a b := by
              intro J a b hab
              dsimp [networkGenerator]
              rw [if_neg hab]
              apply Finset.sum_nonneg
              intro r hr
              dsimp [starArrival]
              positivity
            have hgenerator_rowsum : ∀ J, ∀ a : NetworkState J C (starRoutes J w),
                ∑ b, networkGenerator (starArrival J C w lam) a b = 0 := by
              intro J a
              let q := fun (a b : NetworkState J C (starRoutes J w)) =>
                ∑ r ∈ starRoutes J w,
                  ((if ∀ u, (b.1 u).val = (a.1 u).val + if u = r then 1 else 0 then starArrival J C w lam a r else 0) +
                  (if 0 < (a.1 r).val ∧ ∀ u, (b.1 u).val = (a.1 u).val - if u = r then 1 else 0 then ((a.1 r).val : ℝ) else 0))
              change (∑ b, if a = b then -(∑ c, if c = a then 0 else q a c) else q a b) = 0
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              simp only [ite_true, eq_self]
              have ho : (∑ b ∈ Finset.univ.erase a, if a = b then -(∑ c, if c = a then 0 else q a c) else q a b) =
                  ∑ b ∈ Finset.univ.erase a, q a b := by
                apply Finset.sum_congr rfl
                intro b hb
                rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hb))]
              rw [ho]
              have hz : (∑ c, if c = a then 0 else q a c) = ∑ b ∈ Finset.univ.erase a, q a b := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
                simp only [ite_true, eq_self, zero_add]
                apply Finset.sum_congr rfl
                intro b hb
                rw [if_neg (Finset.ne_of_mem_erase hb)]
              rw [hz, neg_add_cancel]
            have hjoint : ∀ J, max 1 w ≤ J → ∀ k : ℕ, ∀ t : Fin (k+1) → ℝ≥0,
                t 0 = 0 → Monotone t → ∀ s : Fin (k+1) → NetworkState J C (starRoutes J w),
                (P J).real {x | ∀ i, x.1 (t i) = s i} =
                  (P J).real {x | x.1 0 = s 0} *
                    ∏ i : Fin k, NormedSpace.exp (((t i.succ : ℝ) - (t i.castSucc : ℝ)) •
                      networkGenerator (starArrival J C w lam)) (s i.castSucc) (s i.succ) := by
              intro J hJ k t ht0 hmono s
              haveI : IsProbabilityMeasure (P J) := (hP J hJ).1
              let E : Set (RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w))) := {x | ∀ i, x.1 (t i) = s i}
              let D : Set (RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w))) := {x | x.1 0 = s 0}
              have hev : ∀ u : ℝ≥0, Measurable (fun x : RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)) => x.1 u) := by
                intro u
                apply Measurable.of_comap_le
                exact le_iSup (fun v : ℝ≥0 => MeasurableSpace.comap
                  (fun x : RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)) => x.1 v) inferInstance) u
              have hE : MeasurableSet E := by
                simpa only [E, Set.setOf_forall] using
                  MeasurableSet.iInter (fun i => measurableSet_eq_fun (hev (t i)) measurable_const)
              have hsub : E ⊆ D := by
                intro x hx
                have hh := hx 0
                change x.1 0 = s 0
                simpa only [ht0] using hh
              by_cases hd : P J D = 0
              · have he : P J E = 0 := measure_mono_null hsub hd
                change (P J).real E = (P J).real D * _
                simp only [measureReal_def, he, hd, ENNReal.toReal_zero, zero_mul]
              · have hh := ((hP J hJ).2 (s 0) hd).2 k t ht0 hmono s
                simp only [ite_true, one_mul, if_pos rfl] at hh
                change (((P J D)⁻¹ • (P J).restrict D).real E) = _ at hh
                rw [measureReal_ennreal_smul_apply, measureReal_restrict_apply hE,
                  Set.inter_eq_left.mpr hsub, ENNReal.toReal_inv] at hh
                have hdr : (P J).real D ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hd, measure_ne_top _ _⟩
                change ((P J).real D)⁻¹ * (P J).real E = _ at hh
                change (P J).real E = (P J).real D * _
                rw [← hh]
                field_simp
            have htransition_deriv : ∀ (S : Type) [Fintype S] [DecidableEq S]
                (Q : Matrix S S ℝ) (f : S → ℝ) (a : S) (t : ℝ),
                HasDerivAt (fun u : ℝ => ∑ b, NormedSpace.exp (u • Q) a b * f b)
                  (∑ b, NormedSpace.exp (t • Q) a b * ∑ c, Q b c * f c) t := by
              intro S _ _ Q f a t
              letI := Matrix.linftyOpNormedRing (n := S) (α := ℝ)
              letI := Matrix.linftyOpNormedAlgebra (n := S) (R := ℝ) (α := ℝ)
              have hd := hasDerivAt_exp_smul_const Q t
              have he : ∀ b : S, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q) a b)
                  ((NormedSpace.exp (t • Q) * Q) a b) t := by
                intro b
                let e : Matrix S S ℝ →L[ℝ] ℝ :=
                  { toFun := fun M => M a b
                    map_add' := by intros; rfl
                    map_smul' := by intros; rfl
                    cont := by fun_prop }
                exact e.hasFDerivAt.comp_hasDerivAt t hd
              have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => (he b).mul_const (f b))
              convert! hh using 1
              simp only [Matrix.mul_apply, Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro b _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro c _
              ring
            have htransition_one : ∀ (S : Type) [Fintype S] [DecidableEq S]
                (Q : Matrix S S ℝ), (∀ a, ∑ b, Q a b = 0) →
                ∀ (a : S) (t : ℝ), ∑ b, NormedSpace.exp (t • Q) a b = 1 := by
              intro S _ _ Q hQ a t
              have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => ∑ b, NormedSpace.exp (u • Q) a b) 0 t := by
                intro t
                simpa only [mul_one, hQ, mul_zero, Finset.sum_const_zero] using htransition_deriv S Q (fun _ => 1) a t
              have heq := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
              simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using heq
            have hfinite_integral : ∀ (Ω S : Type) [MeasurableSpace Ω] [Fintype S]
                (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Ω → S),
                (∀ s : S, MeasurableSet {ω | Y ω = s}) → ∀ f : S → ℝ,
                Integrable (fun ω => f (Y ω)) μ ∧
                (∫ ω, f (Y ω) ∂μ) = ∑ s : S, μ.real {ω | Y ω = s} * f s := by
              intro Ω S _ _ μ _ Y hY f
              have hI : ∀ s : S, Integrable ({ω | Y ω = s}.indicator (fun _ => f s)) μ :=
                fun s => (integrable_const _).indicator (hY s)
              have heq : (fun ω => f (Y ω)) = fun ω =>
                  ∑ s : S, {ω | Y ω = s}.indicator (fun _ => f s) ω := by
                funext ω
                simp only [Set.indicator_apply, Set.mem_setOf_eq]
                simp
              rw [heq]
              constructor
              · exact integrable_finset_sum _ (fun s _ => hI s)
              · rw [integral_finset_sum _ (fun s _ => hI s)]
                apply Finset.sum_congr rfl
                intro s _
                rw [integral_indicator_const _ (hY s)]
                simp only [smul_eq_mul]
            have hmarkov_cylinder : ∀ (Ω S : Type) [MeasurableSpace Ω] [Fintype S] [DecidableEq S]
                (μ : Measure Ω) (Q : Matrix S S ℝ) (Y : ℝ≥0 → Ω → S),
                (∀ k : ℕ, ∀ t : Fin (k+1) → ℝ≥0, t 0 = 0 → Monotone t → ∀ s : Fin (k+1) → S,
                  μ.real {ω | ∀ i, Y (t i) ω = s i} = μ.real {ω | Y 0 ω = s 0} *
                    ∏ i : Fin k, NormedSpace.exp (((t i.succ : ℝ) - (t i.castSucc : ℝ)) • Q) (s i.castSucc) (s i.succ)) →
                ∀ k : ℕ, ∀ t : Fin (k+1) → ℝ≥0, t 0 = 0 → Monotone t →
                ∀ u : ℝ≥0, t (Fin.last k) ≤ u → ∀ s : Fin (k+1) → S, ∀ b : S,
                  μ.real {ω | (∀ i, Y (t i) ω = s i) ∧ Y u ω = b} =
                    μ.real {ω | ∀ i, Y (t i) ω = s i} *
                      NormedSpace.exp (((u : ℝ) - (t (Fin.last k) : ℝ)) • Q) (s (Fin.last k)) b := by
              intro Ω S _ _ _ μ Q Y hY k t ht0 hmono u hu s b
              let t' : Fin (k+1+1) → ℝ≥0 := Fin.snoc t u
              let s' : Fin (k+1+1) → S := Fin.snoc s b
              have ht'0 : t' 0 = 0 := by simpa [t', Fin.snoc] using ht0
              have ht'mono : Monotone t' := by
                apply Fin.monotone_iff_le_succ.2
                intro i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simpa [t'] using hu
                · simpa only [t', Fin.succ_castSucc, Fin.snoc_castSucc] using hmono (Fin.castSucc_le_succ j)
              have hevent : {ω | ∀ i, Y (t' i) ω = s' i} =
                  {ω | (∀ i, Y (t i) ω = s i) ∧ Y u ω = b} := by
                ext ω
                simp only [Set.mem_setOf_eq, Fin.forall_iff_castSucc, t', s', Fin.snoc_castSucc, Fin.snoc_last]
                tauto
              have hh := hY (k+1) t' ht'0 ht'mono s'
              rw [hevent, Fin.prod_univ_castSucc] at hh
              have hzero : s' 0 = s 0 := by simp [s', Fin.snoc]
              rw [hzero] at hh
              have hprod : (∏ i : Fin k, NormedSpace.exp
                  (((t' i.castSucc.succ : ℝ) - (t' i.castSucc.castSucc : ℝ)) • Q)
                    (s' i.castSucc.castSucc) (s' i.castSucc.succ)) =
                  ∏ i : Fin k, NormedSpace.exp (((t i.succ : ℝ) - (t i.castSucc : ℝ)) • Q)
                    (s i.castSucc) (s i.succ) := by
                apply Finset.prod_congr rfl
                intro i _
                simp only [t', s', Fin.succ_castSucc, Fin.snoc_castSucc]
              rw [hprod] at hh
              have hlast : NormedSpace.exp
                  (((t' (Fin.last k).succ : ℝ) - (t' (Fin.last k).castSucc : ℝ)) • Q)
                    (s' (Fin.last k).castSucc) (s' (Fin.last k).succ) =
                  NormedSpace.exp (((u : ℝ) - (t (Fin.last k) : ℝ)) • Q) (s (Fin.last k)) b := by
                simp [t', s']
              rw [hlast, ← mul_assoc, ← hY k t ht0 hmono s] at hh
              exact hh
            have hmarkov_integral_general : ∀ (Ω A D : Type) [MeasurableSpace Ω] [Fintype A] [Fintype D]
                (μ : Measure Ω) [IsFiniteMeasure μ] (H : Ω → A) (Z : Ω → D)
                (K : A → D → ℝ),
                (∀ a : A, MeasurableSet {ω | H ω = a}) →
                (∀ b : D, MeasurableSet {ω | Z ω = b}) →
                (∀ a b, μ.real {ω | H ω = a ∧ Z ω = b} = μ.real {ω | H ω = a} * K a b) →
                ∀ (g : A → ℝ) (f : A → D → ℝ),
                (∫ ω, g (H ω) * f (H ω) (Z ω) ∂μ) =
                  ∫ ω, g (H ω) * (∑ b : D, K (H ω) b * f (H ω) b) ∂μ := by
              intro Ω A D _ _ _ μ _ H Z K hH hZ hK g f
              have hpair : ∀ p : A × D, MeasurableSet {ω | (H ω, Z ω) = p} := by
                rintro ⟨a, b⟩
                simpa only [Prod.mk.injEq, Set.setOf_and] using (hH a).inter (hZ b)
              have hi := (hfinite_integral Ω (A × D) μ (fun ω => (H ω, Z ω)) hpair
                (fun p => g p.1 * f p.1 p.2)).2
              have hj := (hfinite_integral Ω A μ H hH
                (fun a => g a * ∑ b : D, K a b * f a b)).2
              rw [hi, hj, Fintype.sum_prod_type]
              apply Finset.sum_congr rfl
              intro a _
              simp only [Prod.mk.injEq, hK]
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
            have hmartingale_square : ∀ (Ω : Type) [m : MeasurableSpace Ω]
                (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ),
                Martingale M ℱ μ → (∀ n, Integrable (fun ω => (M n ω)^2) μ) →
                Submartingale (fun n ω => (M n ω)^2) ℱ μ := by
              intro Ω m μ _ ℱ M hM hInt
              refine ⟨fun n => (hM.stronglyAdapted n).pow 2, ?_, hInt⟩
              intro i j hij
              have hc : ConvexOn ℝ Set.univ (fun x : ℝ => x^2) := (by norm_num : Even (2 : ℕ)).convexOn_pow
              have hh := hc.map_condExp_le_of_finiteDimensional (ℱ.le i) (hM.integrable j) (hInt j)
              filter_upwards [hh, hM.condExp_ae_eq hij] with ω hω heq
              simpa only [Function.comp_def, heq] using hω
            have hdiscrete_martingale : ∀ (Ω S : Type) [m : MeasurableSpace Ω] [Fintype S]
                (μ : Measure Ω) [IsFiniteMeasure μ] (Y : ℕ → Ω → S)
                (K : ℕ → S → S → ℝ) (D : ℕ → S → S → ℝ),
                (∀ n s, MeasurableSet {ω | Y n ω = s}) →
                (∀ n (s : Fin (n+1) → S) b,
                  μ.real {ω | (∀ i : Fin (n+1), Y i.val ω = s i) ∧ Y (n+1) ω = b} =
                    μ.real {ω | ∀ i : Fin (n+1), Y i.val ω = s i} * K n (s (Fin.last n)) b) →
                (∀ n a, ∑ b, K n a b * D n a b = 0) →
                ∃ ℱ : Filtration ℕ m,
                  Martingale (fun n ω => ∑ i : Fin n, D i.val (Y i.val ω) (Y (i.val+1) ω)) ℱ μ := by
              intro Ω S m _ μ _ Y K D hY hK hD
              let H : (n : ℕ) → Ω → (Fin (n+1) → S) := fun n ω i => Y i.val ω
              have hH : ∀ n s, MeasurableSet {ω | H n ω = s} := by
                intro n s
                have heq : {ω | H n ω = s} = ⋂ i : Fin (n+1), {ω | Y i.val ω = s i} := by
                  ext ω
                  simp only [Set.mem_setOf_eq, Set.mem_iInter, funext_iff, H]
                rw [heq]
                exact MeasurableSet.iInter (fun i => hY i.val (s i))
              have hHm : ∀ n, @Measurable Ω (Fin (n+1) → S) m ⊤ (H n) := by
                intro n
                letI : MeasurableSpace (Fin (n+1) → S) := ⊤
                exact measurable_to_countable' (hH n)
              let ℱ : Filtration ℕ m :=
                { seq := fun n => MeasurableSpace.comap (H n) ⊤
                  mono' := by
                    intro i j hij T hT
                    obtain ⟨A, hA, rfl⟩ := hT
                    refine ⟨{s : Fin (j+1) → S | (fun k : Fin (i+1) => s (k.castLE (Nat.succ_le_succ hij))) ∈ A}, trivial, ?_⟩
                    rfl
                  le' := fun n => (hHm n).comap_le }
              let M : ℕ → Ω → ℝ := fun n ω => ∑ i : Fin n, D i.val (Y i.val ω) (Y (i.val+1) ω)
              let U : (n : ℕ) → (Fin (n+1) → S) → ℝ :=
                fun n s => ∑ i : Fin n, D i.val (s i.castSucc) (s i.succ)
              have hrep : ∀ n ω, M n ω = U n (H n ω) := by intros; rfl
              have hmeas : ∀ n, @Measurable Ω ℝ (ℱ n) inferInstance (M n) := by
                intro n
                have hh : @Measurable Ω (Fin (n+1) → S) (ℱ n) ⊤ (H n) := Measurable.of_comap_le le_rfl
                have hu : @Measurable (Fin (n+1) → S) ℝ ⊤ inferInstance (U n) := Measurable.of_comap_le le_top
                exact hu.comp hh
              have hInt : ∀ n, Integrable (M n) μ := fun n => (hfinite_integral Ω _ μ (H n) (hH n) (U n)).1
              have hsucc : ∀ n ω, M (n+1) ω = M n ω + D n (Y n ω) (Y (n+1) ω) := by
                intro n ω
                dsimp [M]
                rw [Fin.sum_univ_castSucc]
                rfl
              refine ⟨ℱ, martingale_of_setIntegral_eq_succ (fun n => (hmeas n).stronglyMeasurable) hInt ?_⟩
              intro n T hT
              obtain ⟨A, hA, rfl⟩ := hT
              have hTmeas : MeasurableSet (H n ⁻¹' A) := hHm n hA
              have hh := hmarkov_integral_general Ω (Fin (n+1) → S) S μ (H n) (Y (n+1))
                (fun s b => K n (s (Fin.last n)) b) (hH n) (hY (n+1))
                (fun s b => by simpa only [H, funext_iff] using hK n s b)
                (A.indicator (fun _ => 1)) (fun s b => D n (s (Fin.last n)) b)
              simp only [hD, mul_zero, integral_zero] at hh
              have heq : (fun ω => A.indicator (fun _ => (1 : ℝ)) (H n ω) *
                  D n (H n ω (Fin.last n)) (Y (n+1) ω)) =
                  (H n ⁻¹' A).indicator (fun ω => D n (Y n ω) (Y (n+1) ω)) := by
                funext ω
                by_cases h : H n ω ∈ A <;> simp [Set.indicator, h, H]
              rw [heq, integral_indicator hTmeas] at hh
              have hDInt : Integrable (fun ω => D n (Y n ω) (Y (n+1) ω)) μ := by
                have hh := (hInt (n+1)).sub (hInt n)
                exact hh.congr (ae_of_all _ (fun ω => by dsimp only [Pi.sub_apply]; rw [hsucc]; ring))
              have hEq : M (n+1) = fun ω => M n ω + D n (Y n ω) (Y (n+1) ω) := funext (hsucc n)
              change (∫ ω in H n ⁻¹' A, M n ω ∂μ) = ∫ ω in H n ⁻¹' A, M (n+1) ω ∂μ
              rw [hEq, integral_add (hInt n).integrableOn hDInt.integrableOn, hh, add_zero]
            have hdiscrete_variance : ∀ (Ω S : Type) [m : MeasurableSpace Ω] [Fintype S]
                (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → S)
                (K D : ℕ → S → S → ℝ) (σ : ℝ),
                (∀ n s, MeasurableSet {ω | Y n ω = s}) →
                (∀ n (s : Fin (n+1) → S) b,
                  μ.real {ω | (∀ i : Fin (n+1), Y i.val ω = s i) ∧ Y (n+1) ω = b} =
                    μ.real {ω | ∀ i : Fin (n+1), Y i.val ω = s i} * K n (s (Fin.last n)) b) →
                (∀ n a, ∑ b, K n a b * D n a b = 0) →
                (∀ n a, ∑ b, K n a b * (D n a b)^2 ≤ σ) →
                ∀ n : ℕ,
                Integrable (fun ω => (∑ i : Fin n, D i.val (Y i.val ω) (Y (i.val+1) ω))^2) μ ∧
                (∫ ω, (∑ i : Fin n, D i.val (Y i.val ω) (Y (i.val+1) ω))^2 ∂μ) ≤ n * σ := by
              intro Ω S m _ μ _ Y K D σ hY hK hD hσ
              let H : (n : ℕ) → Ω → (Fin (n+1) → S) := fun n ω i => Y i.val ω
              have hH : ∀ n s, MeasurableSet {ω | H n ω = s} := by
                intro n s
                have heq : {ω | H n ω = s} = ⋂ i : Fin (n+1), {ω | Y i.val ω = s i} := by
                  ext ω
                  simp only [Set.mem_setOf_eq, Set.mem_iInter, funext_iff, H]
                rw [heq]
                exact MeasurableSet.iInter (fun i => hY i.val (s i))
              have hpair : ∀ n (p : (Fin (n+1) → S) × S),
                  MeasurableSet {ω | (H n ω, Y (n+1) ω) = p} := by
                intro n
                rintro ⟨s, b⟩
                simpa only [Prod.mk.injEq, Set.setOf_and] using (hH n s).inter (hY (n+1) b)
              let U : (n : ℕ) → (Fin (n+1) → S) → ℝ :=
                fun n s => ∑ i : Fin n, D i.val (s i.castSucc) (s i.succ)
              let M : ℕ → Ω → ℝ := fun n ω => U n (H n ω)
              let d : ℕ → Ω → ℝ := fun n ω => D n (Y n ω) (Y (n+1) ω)
              have hInt : ∀ n, Integrable (fun ω => (M n ω)^2) μ :=
                fun n => (hfinite_integral Ω _ μ (H n) (hH n) (fun s => (U n s)^2)).1
              have hdInt : ∀ n, Integrable (fun ω => (d n ω)^2) μ := by
                intro n
                exact (hfinite_integral Ω _ μ (fun ω => (H n ω, Y (n+1) ω)) (hpair n)
                  (fun p => (D n (p.1 (Fin.last n)) p.2)^2)).1
              have hcrossInt : ∀ n, Integrable (fun ω => M n ω * d n ω) μ := by
                intro n
                exact (hfinite_integral Ω _ μ (fun ω => (H n ω, Y (n+1) ω)) (hpair n)
                  (fun p => U n p.1 * D n (p.1 (Fin.last n)) p.2)).1
              have hsucc : ∀ n ω, M (n+1) ω = M n ω + d n ω := by
                intro n ω
                dsimp [M, U, H, d]
                rw [Fin.sum_univ_castSucc]
                rfl
              have hcross : ∀ n, (∫ ω, M n ω * d n ω ∂μ) = 0 := by
                intro n
                have hh := hmarkov_integral_general Ω (Fin (n+1) → S) S μ (H n) (Y (n+1))
                  (fun s b => K n (s (Fin.last n)) b) (hH n) (hY (n+1))
                  (fun s b => by simpa only [H, funext_iff] using hK n s b)
                  (U n) (fun s b => D n (s (Fin.last n)) b)
                simpa only [hD, mul_zero, integral_zero, M, d, H, Fin.val_last] using hh
              have hdBound : ∀ n, (∫ ω, (d n ω)^2 ∂μ) ≤ σ := by
                intro n
                have hh := hmarkov_integral_general Ω (Fin (n+1) → S) S μ (H n) (Y (n+1))
                  (fun s b => K n (s (Fin.last n)) b) (hH n) (hY (n+1))
                  (fun s b => by simpa only [H, funext_iff] using hK n s b)
                  (fun _ => 1) (fun s b => (D n (s (Fin.last n)) b)^2)
                simp only [one_mul] at hh
                change (∫ ω, (d n ω)^2 ∂μ) = _ at hh
                rw [hh]
                calc
                  _ ≤ ∫ _ : Ω, σ ∂μ := integral_mono
                    (hfinite_integral Ω _ μ (H n) (hH n) (fun s => ∑ b : S, K n (s (Fin.last n)) b * (D n (s (Fin.last n)) b)^2)).1
                    (integrable_const _) (fun ω => hσ n (Y n ω))
                  _ = σ := integral_const σ |>.trans (by simp)
              have hbound : ∀ n, (∫ ω, (M n ω)^2 ∂μ) ≤ n * σ := by
                intro n
                induction n with
                | zero => simp [M, U]
                | succ n ih =>
                  have heq : (fun ω => (M (n+1) ω)^2) =
                      fun ω => ((M n ω)^2 + 2 * (M n ω * d n ω)) + (d n ω)^2 := by
                    funext ω
                    rw [hsucc]
                    ring
                  erw [heq, integral_add ((hInt n).add ((hcrossInt n).const_mul 2)) (hdInt n),
                    integral_add (hInt n) ((hcrossInt n).const_mul 2), integral_const_mul, hcross, mul_zero, add_zero]
                  have hh := hdBound n
                  push_cast
                  linarith
              exact fun n => ⟨hInt n, hbound n⟩
            have hmartingale_maximal : ∀ (Ω : Type) [m : MeasurableSpace Ω]
                (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ),
                Martingale M ℱ μ → (∀ n, Integrable (fun ω => (M n ω)^2) μ) →
                ∀ (n : ℕ) (δ : ℝ), 0 < δ →
                μ.real {ω | ∃ k : ℕ, k ≤ n ∧ δ ≤ |M k ω|} ≤ (∫ ω, (M n ω)^2 ∂μ) / δ^2 := by
              intro Ω m μ _ ℱ M hM hInt n δ hδ
              let r : ℝ≥0 := ⟨δ^2, sq_nonneg δ⟩
              let E : Set Ω := {ω | (r : ℝ) ≤ (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => (M k ω)^2)}
              have hh := maximal_ineq (hmartingale_square Ω μ ℱ M hM hInt) (fun k ω => sq_nonneg (M k ω)) (ε := r) n
              change (r : ℝ≥0∞) * μ E ≤ ENNReal.ofReal (∫ ω in E, (M n ω)^2 ∂μ) at hh
              have hnon : 0 ≤ ∫ ω in E, (M n ω)^2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
              have hreal := ENNReal.toReal_mono (by simp) hh
              simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hnon] at hreal
              have hEeq : {ω | ∃ k : ℕ, k ≤ n ∧ δ ≤ |M k ω|} = E := by
                ext ω
                simp only [E, Set.mem_setOf_eq, Finset.le_sup'_iff, Finset.mem_range, r, NNReal.coe_mk]
                constructor
                · rintro ⟨k, hk, hd⟩
                  refine ⟨k, by omega, ?_⟩
                  change δ^2 ≤ (M k ω)^2
                  simpa only [sq_abs] using (sq_le_sq₀ hδ.le (abs_nonneg (M k ω))).2 hd
                · rintro ⟨k, hk, hd⟩
                  refine ⟨k, by omega, ?_⟩
                  change δ^2 ≤ (M k ω)^2 at hd
                  apply (sq_le_sq₀ hδ.le (abs_nonneg (M k ω))).1
                  simpa only [sq_abs] using hd
              rw [hEeq]
              apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
              calc
                μ.real E * δ^2 = (r : ℝ) * μ.real E := by change μ.real E * δ^2 = δ^2 * μ.real E; exact mul_comm _ _
                _ ≤ ∫ ω in E, (M n ω)^2 ∂μ := hreal
                _ ≤ ∫ ω, (M n ω)^2 ∂μ := setIntegral_le_integral (hInt n) (ae_of_all _ (fun ω => sq_nonneg _))
            have hdiscrete_maximal : ∀ (Ω S : Type) [m : MeasurableSpace Ω] [Fintype S]
                (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → S)
                (K D : ℕ → S → S → ℝ) (σ : ℝ),
                (∀ n s, MeasurableSet {ω | Y n ω = s}) →
                (∀ n (s : Fin (n+1) → S) b,
                  μ.real {ω | (∀ i : Fin (n+1), Y i.val ω = s i) ∧ Y (n+1) ω = b} =
                    μ.real {ω | ∀ i : Fin (n+1), Y i.val ω = s i} * K n (s (Fin.last n)) b) →
                (∀ n a, ∑ b, K n a b * D n a b = 0) →
                (∀ n a, ∑ b, K n a b * (D n a b)^2 ≤ σ) →
                ∀ (n : ℕ) (δ : ℝ), 0 < δ →
                μ.real {ω | ∃ k : ℕ, k ≤ n ∧ δ ≤ |∑ i : Fin k, D i.val (Y i.val ω) (Y (i.val+1) ω)|} ≤
                  (n : ℝ) * σ / δ^2 := by
              intro Ω S m _ μ _ Y K D σ hY hK hD hσ n δ hδ
              obtain ⟨ℱ, hM⟩ := hdiscrete_martingale Ω S μ Y K D hY hK hD
              have hv := hdiscrete_variance Ω S μ Y K D σ hY hK hD hσ
              exact (hmartingale_maximal Ω μ ℱ _ hM (fun n => (hv n).1) n δ hδ).trans
                (div_le_div_of_nonneg_right (hv n).2 (sq_nonneg δ))
            have hfinite_variance : ∀ (S : Type) [Fintype S] (p f : S → ℝ),
                (∑ b, p b) = 1 →
                (∑ b, p b * (f b - ∑ c, p c * f c)) = 0 ∧
                ∀ a : S, (∑ b, p b * (f b - ∑ c, p c * f c)^2) ≤
                  ∑ b, p b * (f b - f a)^2 := by
              intro S _ p f hp
              let m : ℝ := ∑ c, p c * f c
              have hmean : ∑ b, p b * (f b - m) = 0 := by
                simp_rw [mul_sub]
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp]
                dsimp [m]
                ring
              refine ⟨hmean, ?_⟩
              intro a
              have halg : ∀ c : ℝ, (∑ b, p b * (f b - c)^2) =
                  (∑ b, p b * (f b)^2) - 2*c*m + c^2 := by
                intro c
                calc
                  _ = ∑ b, ((p b * (f b)^2 - (2*c)*(p b*f b)) + c^2*p b) := by
                    apply Finset.sum_congr rfl
                    intros
                    ring
                  _ = _ := by
                    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp]
                    dsimp [m]
                    ring
              change (∑ b, p b * (f b - m)^2) ≤ _
              rw [halg, halg]
              nlinarith [sq_nonneg (m - f a)]
            have htransition_error : ∀ (S : Type) [Fintype S] [DecidableEq S]
                (Q : Matrix S S ℝ) (f : S → ℝ) (ε : ℝ), 0 < ε →
                ∀ᶠ h : ℝ in nhds 0, ∀ a : S,
                  |(∑ b, NormedSpace.exp (h • Q) a b * f b) - f a - h*(∑ b, Q a b * f b)| ≤ ε * |h| := by
              intro S _ _ Q f ε hε
              apply Filter.eventually_all.2
              intro a
              have hd := htransition_deriv S Q f a 0
              have hh := hd.isLittleO.bound hε
              simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_apply, ite_mul, zero_mul,
                Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_mul, sub_zero, smul_eq_mul, Real.norm_eq_abs] using hh
            have htransition_local_noise : ∀ (S : Type) [Fintype S] [DecidableEq S]
                (Q : Matrix S S ℝ) (f : S → ℝ) (v ε : ℝ), 0 < ε →
                (∀ a, ∑ b, Q a b * (f b - f a)^2 ≤ v) →
                ∀ᶠ h : ℝ in nhds 0, 0 ≤ h → ∀ a : S,
                  (∑ b, NormedSpace.exp (h • Q) a b * (f b - f a)^2) ≤ h*(v+ε) := by
              intro S _ _ Q f v ε hε hv
              have he : ∀ᶠ h : ℝ in nhds 0, ∀ a : S,
                  |(∑ b, NormedSpace.exp (h • Q) a b * (f b-f a)^2) - h*(∑ b, Q a b*(f b-f a)^2)| ≤ ε*|h| := by
                apply Filter.eventually_all.2
                intro a
                filter_upwards [htransition_error S Q (fun b => (f b-f a)^2) ε hε] with h hh
                simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] using hh a
              filter_upwards [he] with h hh hhpos a
              have ha := (le_abs_self _).trans (hh a)
              rw [abs_of_nonneg hhpos] at ha
              have hb := mul_le_mul_of_nonneg_left (hv a) hhpos
              linarith
            have hgronwall_sum : ∀ (a : ℕ → ℝ) (n : ℕ) (r h K : ℝ),
                (∀ k, 0 ≤ a k) → 0 ≤ r → 0 ≤ h → 0 ≤ K →
                (∀ k ≤ n, a k ≤ r + h*K*(∑ i ∈ Finset.range k, a i)) →
                a n ≤ r * Real.exp (h*K*n) := by
              intro a n r h K ha hr hh hK hab
              let u : ℕ → ℝ := fun k => r + h*K*(∑ i ∈ Finset.range (min k n), a i)
              have hu0 : u 0 = r := by simp [u]
              have hunon : ∀ k, 0 ≤ u k := by
                intro k
                exact add_nonneg hr (mul_nonneg (mul_nonneg hh hK) (Finset.sum_nonneg (fun i _ => ha i)))
              have hu : ∀ k ≥ 0, u (k+1) ≤ (1+h*K)*u k + 0 := by
                intro k _
                by_cases hk : k < n
                · have hk1 : k+1 ≤ n := by omega
                  have hau : a k ≤ u k := by simpa only [u, min_eq_left hk.le] using hab k hk.le
                  have heq : u (k+1) = u k + h*K*a k := by
                    simp only [u, min_eq_left hk.le, min_eq_left hk1, Finset.sum_range_succ]
                    ring
                  rw [heq]
                  have hm := mul_le_mul_of_nonneg_left hau (mul_nonneg hh hK)
                  linarith
                · have hnk : n ≤ k := by omega
                  have heq : u (k+1) = u k := by simp [u, min_eq_right hnk, min_eq_right (by omega : n ≤ k+1)]
                  rw [heq]
                  nlinarith [hunon k, mul_nonneg hh hK]
              have hb := discrete_gronwall (n₀ := 0) (u := u) (b := fun _ => 0) (c := fun _ => h*K)
                (by rw [hu0]; exact hr) hu (fun _ _ => mul_nonneg hh hK) (fun _ _ => le_rfl) (n := n) (Nat.zero_le n)
              have hs : u n ≤ r * Real.exp (h*K*n) := by
                simpa [hu0, Nat.Ico_zero_eq_range, mul_comm] using hb
              exact (show a n ≤ u n by simpa only [u, min_self] using hab n le_rfl).trans hs
            have hsampled_fluctuation : ∀ (Ω S : Type) [MeasurableSpace Ω] [Fintype S] [DecidableEq S]
                (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Matrix S S ℝ) (Y : ℝ≥0 → Ω → S),
                (∀ t s, MeasurableSet {ω | Y t ω = s}) →
                (∀ k : ℕ, ∀ t : Fin (k+1) → ℝ≥0, t 0 = 0 → Monotone t → ∀ s : Fin (k+1) → S,
                  μ.real {ω | ∀ i, Y (t i) ω = s i} = μ.real {ω | Y 0 ω = s 0} *
                    ∏ i : Fin k, NormedSpace.exp (((t i.succ : ℝ) - (t i.castSucc : ℝ)) • Q) (s i.castSucc) (s i.succ)) →
                (∀ a, ∑ b, Q a b = 0) → ∀ (f : S → ℝ) (v ε : ℝ), 0 < ε →
                (∀ a, ∑ b, Q a b*(f b-f a)^2 ≤ v) →
                ∀ᶠ h : ℝ in nhds 0, ∀ hh : 0 ≤ h, ∀ (m : ℕ) (δ : ℝ), 0 < δ →
                μ.real {ω | ∃ k : ℕ, k ≤ m ∧ δ ≤ |∑ i : Fin k,
                  (f (Y (((i.val+1 : ℕ) : ℝ≥0) * ⟨h, hh⟩) ω) -
                    ∑ b, NormedSpace.exp (h • Q) (Y ((i.val : ℝ≥0) * ⟨h, hh⟩) ω) b * f b)|} ≤
                  (m : ℝ) * h * (v+ε) / δ^2 := by
              intro Ω S _ _ _ μ _ Q Y hY hjoint hrow f v ε hε hv
              filter_upwards [htransition_local_noise S Q f v ε hε hv] with h hn hh m δ hδ
              let t : ℝ≥0 := ⟨h, hh⟩
              let Z : ℕ → Ω → S := fun n ω => Y ((n : ℝ≥0)*t) ω
              let T : Matrix S S ℝ := NormedSpace.exp (h • Q)
              let K : ℕ → S → S → ℝ := fun _ a b => T a b
              let D : ℕ → S → S → ℝ := fun _ a b => f b - ∑ c, T a c * f c
              have hZ : ∀ n s, MeasurableSet {ω | Z n ω = s} := fun n s => hY _ s
              have hK : ∀ n (s : Fin (n+1) → S) b,
                  μ.real {ω | (∀ i : Fin (n+1), Z i.val ω = s i) ∧ Z (n+1) ω = b} =
                    μ.real {ω | ∀ i : Fin (n+1), Z i.val ω = s i} * K n (s (Fin.last n)) b := by
                intro n s b
                have ht0 : ((0 : Fin (n+1)).val : ℝ≥0)*t = 0 := by simp
                have hmono : Monotone (fun i : Fin (n+1) => (i.val : ℝ≥0)*t) := by
                  intro i j hij
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) t.2
                have hle : ((Fin.last n).val : ℝ≥0)*t ≤ ((n+1 : ℕ) : ℝ≥0)*t := by
                  gcongr
                  exact_mod_cast Nat.le_succ n
                have hc := hmarkov_cylinder Ω S μ Q Y hjoint n (fun i => (i.val : ℝ≥0)*t) ht0 hmono
                  (((n+1 : ℕ) : ℝ≥0)*t) hle s b
                have heq : (((((n+1 : ℕ) : ℝ≥0)*t : ℝ≥0) : ℝ) -
                    ((((Fin.last n).val : ℝ≥0)*t : ℝ≥0) : ℝ)) = h := by
                  change (((n+1 : ℕ) : ℝ)*h - (n : ℝ)*h) = h
                  push_cast
                  ring
                simpa only [heq, Z, K, T] using hc
              have hD : ∀ n a, ∑ b, K n a b * D n a b = 0 := by
                intro n a
                simpa only [K, D, T] using (hfinite_variance S (NormedSpace.exp (h • Q) a) f (htransition_one S Q hrow a h)).1
              have hσ : ∀ n a, ∑ b, K n a b * (D n a b)^2 ≤ h*(v+ε) := by
                intro n a
                simpa only [K, D, T] using ((hfinite_variance S (NormedSpace.exp (h • Q) a) f (htransition_one S Q hrow a h)).2 a).trans (hn hh a)
              have hm := hdiscrete_maximal Ω S μ Z K D (h*(v+ε)) hZ hK hD hσ m δ hδ
              convert! hm using 1
              ring
            have heuler_error : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
                (f : ℝ → E) (v : E → E) (K L : ℝ≥0),
                (∀ t, HasDerivAt f (v (f t)) t) → LipschitzWith K v → LipschitzWith L f →
                ∀ (t h : ℝ), 0 ≤ h →
                ‖f (t+h) - f t - h • v (f t)‖ ≤ (K : ℝ)*L*h^2 := by
              intro E _ _ _ f v K L hd hv hf t h hh
              have hc : Continuous (fun u => v (f u)) := hv.continuous.comp hf.continuous
              have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := t+h)
                (fun u _ => hd u) (hc.intervalIntegrable _ _)
              have heq : f (t+h) - f t - h • v (f t) = ∫ u in t..(t+h), v (f u) - v (f t) := by
                rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (intervalIntegrable_const),
                  hi, intervalIntegral.integral_const]
                congr 1
                simp
              rw [heq]
              have hb : ∀ u ∈ Set.uIoc t (t+h), ‖v (f u) - v (f t)‖ ≤ (K : ℝ)*L*h := by
                intro u hu
                rw [Set.uIoc_of_le (by linarith : t ≤ t+h)] at hu
                have huabs : |u-t| ≤ h := by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
                have h1 := hv.dist_le_mul (f u) (f t)
                have h2 := hf.dist_le_mul u t
                rw [dist_eq_norm] at h1
                rw [Real.dist_eq] at h2
                simpa only [mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left huabs L.2)) K.2)
              have hn := intervalIntegral.norm_integral_le_of_norm_le_const hb
              rw [abs_of_nonneg (by linarith : 0 ≤ (t+h)-t)] at hn
              nlinarith
            have hgrid_gronwall : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
                (y z M : ℕ → E) (v : E → E) (n : ℕ) (r h K ε : ℝ),
                0 ≤ r → 0 ≤ h → 0 ≤ K → 0 ≤ ε →
                (∀ k ≤ n, ‖M k‖ ≤ r) →
                (∀ i < n, ‖v (y i)-v (z i)‖ ≤ K*‖y i-z i‖) →
                (∀ k ≤ n, ‖(y k-z k)-M k-h • (∑ i ∈ Finset.range k, (v (y i)-v (z i)))‖ ≤ (k : ℝ)*h*ε) →
                ‖y n-z n‖ ≤ (r+(n : ℝ)*h*ε)*Real.exp (h*K*n) := by
              intro E _ _ y z M v n r h K ε hr hh hK hε hM hv hErr
              apply hgronwall_sum (fun k => ‖y k-z k‖) n (r+n*h*ε) h K
                (fun k => norm_nonneg _) (by positivity) hh hK
              intro k hk
              have hmul : (k : ℝ)*h*ε ≤ (n : ℝ)*h*ε := by gcongr
              have hsum : ‖h • (∑ i ∈ Finset.range k, (v (y i)-v (z i)))‖ ≤
                  h*K*(∑ i ∈ Finset.range k, ‖y i-z i‖) := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
                calc
                  _ ≤ h * (∑ i ∈ Finset.range k, ‖v (y i)-v (z i)‖) :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh
                  _ ≤ h * (∑ i ∈ Finset.range k, K*‖y i-z i‖) := by
                    gcongr with i hi
                    exact hv i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
                  _ = _ := by simp only [← Finset.mul_sum, mul_assoc]
              have htri : ‖y k-z k‖ ≤
                  ‖(y k-z k)-M k-h • (∑ i ∈ Finset.range k, (v (y i)-v (z i)))‖ +
                    ‖M k‖ + ‖h • (∑ i ∈ Finset.range k, (v (y i)-v (z i)))‖ := by
                have heq : y k-z k = ((y k-z k)-M k-h • (∑ i ∈ Finset.range k, (v (y i)-v (z i)))) +
                    M k + h • (∑ i ∈ Finset.range k, (v (y i)-v (z i))) := by abel
                calc
                  _ = ‖(((y k-z k)-M k-h • (∑ i ∈ Finset.range k, (v (y i)-v (z i))))) +
                    M k + h • (∑ i ∈ Finset.range k, (v (y i)-v (z i)))‖ := congrArg norm heq
                  _ ≤ _ := by
                    have h1 := norm_add_le (((y k-z k)-M k-h • (∑ i ∈ Finset.range k, (v (y i)-v (z i))))) (M k)
                    have h2 := norm_add_le ((((y k-z k)-M k-h • (∑ i ∈ Finset.range k, (v (y i)-v (z i))))) + M k)
                      (h • (∑ i ∈ Finset.range k, (v (y i)-v (z i))))
                    linarith
              linarith [hErr k hk, hM k hk]
            have hnetwork_sampled_fluctuation : ∀ J, max 1 w ≤ J → ∀ n : Fin C,
                ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in nhds 0, ∀ hh : 0 ≤ h,
                ∀ (m : ℕ) (δ : ℝ), 0 < δ →
                (P J).real {ω | ∃ k : ℕ, k ≤ m ∧ δ ≤ |∑ i : Fin k,
                  (A (empirical (ω.1 (((i.val+1 : ℕ) : ℝ≥0) * ⟨h, hh⟩))) n.castSucc -
                    ∑ b : NetworkState J C (starRoutes J w),
                      NormedSpace.exp (h • networkGenerator (starArrival J C w lam))
                        (ω.1 ((i.val : ℝ≥0) * ⟨h, hh⟩)) b * A (empirical b) n.castSucc)|} ≤
                  (m : ℝ)*h*((w : ℝ)*(lam+C)/J+ε)/δ^2 := by
              intro J hJ n ε hε
              haveI : IsProbabilityMeasure (P J) := (hP J hJ).1
              have hev : ∀ t : ℝ≥0, Measurable (fun ω : RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)) => ω.1 t) := by
                intro t
                apply Measurable.of_comap_le
                exact le_iSup (fun u : ℝ≥0 => MeasurableSpace.comap
                  (fun ω : RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)) => ω.1 u) inferInstance) t
              exact hsampled_fluctuation _ _ (P J) (networkGenerator (starArrival J C w lam))
                (fun t ω => ω.1 t)
                (fun t s => measurableSet_eq_fun (hev t) measurable_const)
                (hjoint J hJ) (hgenerator_rowsum J)
                (fun a => A (empirical a) n.castSucc) ((w : ℝ)*(lam+C)/J) ε hε
                (fun a => hgenerator_noise J hJ a n)
            have hαtime_lipschitz : ∀ z, LipschitzWith L (α z) := by
              intro z
              apply lipschitzWith_of_nnnorm_deriv_le (fun t => ((hα z).2 t).differentiableAt)
              intro t
              rw [((hα z).2 t).deriv]
              exact hWbound (α z t)
            have hF_cumulative_euler : ∀ z ∈ simplex C, ∀ t h : ℝ≥0,
                ‖A (F z (t+h)) - A (F z t) - (h : ℝ) • V (F z t)‖ ≤
                  ‖B.toContinuousLinearMap‖ *
                    ((‖B.symm.toContinuousLinearMap‖₊ * K' : ℝ≥0) : ℝ) * L * (h : ℝ)^2 := by
              intro z hz t h
              have he := heuler_error (Fin (C+1) → ℝ) (α z) W
                (‖B.symm.toContinuousLinearMap‖₊ * K') L (hα z).2 hWlip (hαtime_lipschitz z)
                (t : ℝ) (h : ℝ) h.2
              have hclip : clip (α z (t : ℝ)) = α z (t : ℝ) := hclipfix _ (hαsimplex z hz t t.2)
              have heq : A (F z (t+h)) - A (F z t) - (h : ℝ) • V (F z t) =
                  B (α z ((t : ℝ)+(h : ℝ)) - α z (t : ℝ) - (h : ℝ) • W (α z (t : ℝ))) := by
                rw [map_sub, map_sub, map_smul]
                simp only [hBA, F, NNReal.coe_add]
                have hh : B (W (α z (t : ℝ))) = V (α z (t : ℝ)) := by
                  dsimp [W]
                  rw [B.apply_symm_apply, hclip]
                rw [hBA] at hh
                rw [hh]
              rw [heq]
              exact (B.toContinuousLinearMap.le_opNorm _).trans
                (by
                  have hh := mul_le_mul_of_nonneg_left he (norm_nonneg B.toContinuousLinearMap)
                  convert! hh using 1 <;> ring)
            let X : (J : ℕ) → RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)) →
                (ℝ≥0 → (Fin (C+1) → ℝ)) := fun _ ω t => empirical (ω.1 t)
            let bad : (J N : ℕ) → ℝ → Set (RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w))) :=
              fun J N δ => {ω | ¬ ∀ t : ℝ≥0, t ≤ N → dist (X J ω t) (F (X J ω 0) t) < δ}
            have hweak_of_concentration :
                (∀ N : ℕ, ∀ δ : ℝ, 0 < δ → Filter.Tendsto
                  (fun J => (P J).real (bad J N δ)) Filter.atTop (nhds 0)) →
                WeakJ1 (fun J => empiricalLaw (P J)) (rho.map F) := by
              intro hcon f hf hb hc
              obtain ⟨b, hb⟩ := hb
              have hb0 : 0 ≤ b := (abs_nonneg (f (fun _ _ => 0))).trans (hb _)
              let g : (J : ℕ) → RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)) → ℝ :=
                fun J ω => f (X J ω) - f (F (X J ω 0))
              have hgmeas : ∀ J, Measurable (g J) := by
                intro J
                exact (hf.comp (hemp_meas J)).sub
                  (hf.comp (hFmeas.comp ((measurable_pi_apply 0).comp (hemp_meas J))))
              have hgbound : ∀ J ω, |g J ω| ≤ 2*b := by
                intro J ω
                exact (abs_sub _ _).trans (by linarith [hb (X J ω), hb (F (X J ω 0))])
              have hgInt : ∀ J, max 1 w ≤ J → Integrable (g J) (P J) := by
                intro J hJ
                haveI : IsProbabilityMeasure (P J) := (hP J hJ).1
                exact ⟨(hgmeas J).aestronglyMeasurable,
                  HasFiniteIntegral.of_bounded (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hgbound J ω))⟩
              have hgzero : Filter.Tendsto (fun J => ∫ ω, g J ω ∂P J) Filter.atTop (nhds 0) := by
                apply Metric.tendsto_nhds.2
                intro ε hε
                obtain ⟨N, δ, hδ, htube⟩ := htesttube f hc (ε/2) (half_pos hε)
                have hlim : Filter.Tendsto (fun J => ε/2 + 2*b * (P J).real (bad J N δ)) Filter.atTop (nhds (ε/2)) := by
                  simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul (hcon N δ hδ))
                have hevent : ∀ᶠ J in Filter.atTop, ε/2 + 2*b * (P J).real (bad J N δ) < ε :=
                  hlim.eventually (gt_mem_nhds (by linarith))
                filter_upwards [Filter.eventually_ge_atTop (max 1 w), hevent] with J hJ heJ
                haveI : IsProbabilityMeasure (P J) := (hP J hJ).1
                let Bf : Set (RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w))) := {ω | ε/2 ≤ |g J ω|}
                have hBf : MeasurableSet Bf := measurableSet_le measurable_const (hgmeas J).abs
                have hsub : Bf ⊆ bad J N δ := by
                  intro ω hω hnot
                  have hJpos : 0 < J := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hJ)
                  have hh := htube (X J ω 0) (hemp_simplex J hJpos (ω.1 0))
                    ⟨X J ω, hemp_cadlag J ω⟩ hnot
                  exact not_lt_of_ge hω hh
                have hupper : ∀ ω, |g J ω| ≤ ε/2 + Bf.indicator (fun _ => 2*b) ω := by
                  intro ω
                  by_cases hω : ω ∈ Bf
                  · rw [Set.indicator_of_mem hω]
                    linarith [hgbound J ω]
                  · rw [Set.indicator_of_notMem hω]
                    have hh : |g J ω| < ε/2 := lt_of_not_ge hω
                    linarith
                have hIupper : Integrable (fun ω => ε/2 + Bf.indicator (fun _ => 2*b) ω) (P J) :=
                  (integrable_const _).add ((integrable_const _).indicator hBf)
                have hbound : |∫ ω, g J ω ∂P J| ≤ ε/2 + 2*b * (P J).real (bad J N δ) := by
                  calc
                    |∫ ω, g J ω ∂P J| ≤ ∫ ω, |g J ω| ∂P J := by
                      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (g J)
                    _ ≤ ∫ ω, ε/2 + Bf.indicator (fun _ => 2*b) ω ∂P J :=
                      integral_mono (hgInt J hJ).abs hIupper hupper
                    _ = ε/2 + 2*b * (P J).real Bf := by
                      rw [integral_add (integrable_const _) ((integrable_const _).indicator hBf), integral_const,
                        integral_indicator_const _ hBf]
                      simp [smul_eq_mul, mul_comm]
                    _ ≤ ε/2 + 2*b * (P J).real (bad J N δ) := by
                      have hm : 2*b * (P J).real Bf ≤ 2*b * (P J).real (bad J N δ) :=
                        mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top (P J) _))
                          (mul_nonneg (by norm_num) hb0)
                      linarith
                simpa only [dist_zero_right, Real.norm_eq_abs] using hbound.trans_lt heJ
              have hdet := hdeterministic f hf ⟨b, hb⟩ hc
              have hsum := hgzero.add hdet
              simp only [zero_add] at hsum
              apply Filter.Tendsto.congr' _ hsum
              filter_upwards [Filter.eventually_ge_atTop (max 1 w)] with J hJ
              haveI : IsProbabilityMeasure (P J) := (hP J hJ).1
              have hi1 : Integrable (fun ω => f (X J ω)) (P J) :=
                ⟨(hf.comp (hemp_meas J)).aestronglyMeasurable,
                  HasFiniteIntegral.of_bounded (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hb (X J ω)))⟩
              have hi2 : Integrable (fun ω => f (F (X J ω 0))) (P J) :=
                ⟨(hf.comp (hFmeas.comp ((measurable_pi_apply 0).comp (hemp_meas J)))).aestronglyMeasurable,
                  HasFiniteIntegral.of_bounded (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hb (F (X J ω 0))))⟩
              rw [integral_map hFmeas.aemeasurable hf.aestronglyMeasurable,
                integral_map (measurable_pi_apply 0).aemeasurable (hf.comp hFmeas).aestronglyMeasurable]
              have hm1 : (∫ x, f (F (x 0)) ∂empiricalLaw (P J)) = ∫ ω, f (F (X J ω 0)) ∂P J := by
                exact integral_map_of_stronglyMeasurable (hemp_meas J)
                  (((hf.comp hFmeas).comp (measurable_pi_apply 0)).stronglyMeasurable)
              have hm2 : (∫ x, f x ∂empiricalLaw (P J)) = ∫ ω, f (X J ω) ∂P J := by
                exact integral_map_of_stronglyMeasurable (hemp_meas J) hf.stronglyMeasurable
              rw [hm1, hm2]
              dsimp only [g]
              rw [integral_sub hi1 hi2]
              ring
            refine ⟨F, hFmeas, ?_, ?_⟩
            · intro z hz
              exact ⟨hFsol z hz, fun x hx => hunique z hz x (F z) hx (hFsol z hz)⟩
            · apply hweak_of_concentration
              intro N δ hδ
              by_cases hN : N = 0
              · apply Filter.Tendsto.congr' _ tendsto_const_nhds
                filter_upwards [Filter.eventually_gt_atTop 0] with J hJ
                have hbad : bad J N δ = ∅ := by
                  ext ω
                  simp only [bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
                  intro t ht
                  have ht0 : t = 0 := by simpa only [hN, Nat.cast_zero, le_zero_iff] using ht
                  subst t
                  have hs := (hFsol (X J ω 0) (hemp_simplex J hJ (ω.1 0))).2.1
                  rw [hs, dist_self]
                  exact hδ
                simp only [hbad, measureReal_empty]
              · by_cases hδlarge : 1 < δ
                · apply Filter.Tendsto.congr' _ tendsto_const_nhds
                  filter_upwards [Filter.eventually_gt_atTop 0] with J hJ
                  have hbad : bad J N δ = ∅ := by
                    ext ω
                    simp only [bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
                    intro t ht
                    have hx := hemp_simplex J hJ (ω.1 t)
                    have hf := (hFsol (X J ω 0) (hemp_simplex J hJ (ω.1 0))).2.2.1 t
                    have hd : dist (X J ω t) (F (X J ω 0) t) ≤ 1 := by
                      apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)).2
                      intro n
                      rw [Real.dist_eq]
                      exact abs_le.mpr ⟨by linarith [(hcoordinate _ hx n).1, (hcoordinate _ hx n).2,
                        (hcoordinate _ hf n).1, (hcoordinate _ hf n).2],
                        by linarith [(hcoordinate _ hx n).1, (hcoordinate _ hx n).2,
                          (hcoordinate _ hf n).1, (hcoordinate _ hf n).2]⟩
                    exact hd.trans_lt hδlarge
                  simp only [hbad, measureReal_empty]
                · let r : ℝ := δ / (4 * (‖B.symm.toContinuousLinearMap‖ + 1) * Real.exp ((K : ℝ) * N))
                  have hr : 0 < r := by dsimp [r]; positivity
                  let η : ℝ := r / (3 * ((N : ℝ) + 1))
                  have hη : 0 < η := by dsimp [η]; positivity
                  let D : ℝ := (C : ℝ) * N * ((w : ℝ) * (lam+C) + 1) / r^2
                  have hD : 0 ≤ D := by dsimp [D]; positivity
                  have hbound : ∀ᶠ J in Filter.atTop, (P J).real (bad J N δ) ≤ D / J := by
                    filter_upwards [Filter.eventually_ge_atTop (max 1 w), hgenerator_drift_uniform η hη]
                      with J hJ hDrift
                    haveI : IsProbabilityMeasure (P J) := (hP J hJ).1
                    have hJpos : 0 < J := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hJ)
                    have hnoise : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in nhds 0, ∀ n : Fin C,
                        ∀ hh : 0 ≤ h, ∀ (m : ℕ) (d : ℝ), 0 < d →
                        (P J).real {ω | ∃ k : ℕ, k ≤ m ∧ d ≤ |∑ i : Fin k,
                          (A (empirical (ω.1 (((i.val+1 : ℕ) : ℝ≥0) * ⟨h, hh⟩))) n.castSucc -
                            ∑ b : NetworkState J C (starRoutes J w),
                              NormedSpace.exp (h • networkGenerator (starArrival J C w lam))
                                (ω.1 ((i.val : ℝ≥0) * ⟨h, hh⟩)) b * A (empirical b) n.castSucc)|} ≤
                          (m : ℝ)*h*((w : ℝ)*(lam+C)/J+ε)/d^2 := by
                      intro ε hε
                      exact Filter.eventually_all.2 (fun n => hnetwork_sampled_fluctuation J hJ n ε hε)
                    let Q := networkGenerator (starArrival J C w lam)
                    let st : ℕ → ℝ≥0 := fun k => ⟨(N : ℝ) / 2^k, by positivity⟩
                    let Ev : ℕ → Set (RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w))) :=
                      fun k => {ω | ∃ i : ℕ, i ≤ 2^k ∧ δ/2 ≤ dist (X J ω ((i : ℝ≥0) * st k))
                        (F (X J ω 0) ((i : ℝ≥0) * st k))}
                    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
                    have hDJ : 0 ≤ D / J := div_nonneg hD (Nat.cast_nonneg _)
                    have htend : Filter.Tendsto (fun k : ℕ => (N : ℝ) / 2^k) Filter.atTop (nhds 0) :=
                      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
                    have hEvmono : Monotone Ev := by
                      apply monotone_nat_of_le_succ
                      intro k ω hω
                      obtain ⟨i, hi, hd⟩ := hω
                      refine ⟨2*i, by rw [pow_succ, mul_comm 2 i]; exact Nat.mul_le_mul_right 2 hi, ?_⟩
                      have hpt : ((2*i : ℕ) : ℝ≥0) * st (k+1) = (i : ℝ≥0) * st k := by
                        apply NNReal.eq
                        show (((2*i : ℕ) : ℝ≥0) : ℝ) * ((N:ℝ)/2^(k+1)) = ((i : ℝ≥0) : ℝ) * ((N:ℝ)/2^k)
                        push_cast
                        rw [pow_succ]
                        field_simp
                      rw [hpt]; exact hd
                    have hbadsub : bad J N δ ⊆ ⋃ k, Ev k := by
                      intro ω hω
                      simp only [bad, Set.mem_setOf_eq, not_forall, not_lt] at hω
                      obtain ⟨t, htN, htd⟩ := hω
                      rw [Set.mem_iUnion]
                      let g : ℝ≥0 → ℝ := fun s => dist (X J ω s) (F (X J ω 0) s)
                      have hg : ContinuousWithinAt g (Set.Ioi t) t := by
                        have h1 : ContinuousWithinAt (X J ω) (Set.Ioi t) t := (hemp_cadlag J ω t).1
                        have h2 : ContinuousWithinAt (F (X J ω 0)) (Set.Ioi t) t :=
                          (hFcont _).continuousWithinAt
                        exact h1.dist h2
                      rcases eq_or_lt_of_le htN with hteq | htlt
                      · refine ⟨0, 1, by simp, ?_⟩
                        have hpt : ((1 : ℕ) : ℝ≥0) * st 0 = t := by
                          apply NNReal.eq; rw [hteq]; show (((1:ℕ):ℝ≥0):ℝ) * ((N:ℝ)/2^0) = ((N:ℝ≥0):ℝ); push_cast; ring
                        rw [hpt]; linarith
                      · have hgt : δ/2 < g t := by
                          show δ/2 < dist (X J ω t) (F (X J ω 0) t)
                          linarith
                        have hev : ∀ᶠ s in nhdsWithin t (Set.Ioi t), δ/2 < g s :=
                          hg.eventually (lt_mem_nhds hgt)
                        obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
                        have hu' : (t : ℝ) < u := by exact_mod_cast hu
                        have htN' : (t : ℝ) < N := by exact_mod_cast htlt
                        have hpos : 0 < min ((u:ℝ) - t) ((N:ℝ) - t) := lt_min (by linarith) (by linarith)
                        obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
                        have hkpos : 0 < (N : ℝ) / 2^k := by positivity
                        have hk1 : (N : ℝ) / 2^k < (u:ℝ) - t := lt_of_lt_of_le hk (min_le_left _ _)
                        have hk2 : (N : ℝ) / 2^k < (N:ℝ) - t := lt_of_lt_of_le hk (min_le_right _ _)
                        have hfl := Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hkpos.le)
                        have hfl2 := Nat.lt_floor_add_one ((t:ℝ) / ((N : ℝ) / 2^k))
                        have hfl' := (le_div_iff₀ hkpos).1 hfl
                        have hfl2' := (div_lt_iff₀ hkpos).1 hfl2
                        have hpc : (((⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ + 1 : ℕ) : ℝ≥0) * st k : ℝ≥0) =
                            ((⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ : ℝ) + 1) * ((N : ℝ) / 2^k) := by
                          show ((((⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ + 1 : ℕ) : ℝ≥0)) : ℝ) * ((N:ℝ)/2^k) = _
                          push_cast; ring
                        have h2k : (2:ℝ)^k * ((N : ℝ) / 2^k) = N := by field_simp
                        have hdist := add_mul (⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ : ℝ) 1 ((N : ℝ) / 2^k)
                        rw [one_mul] at hdist
                        have key1 : ((⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ : ℝ) + 1) * ((N : ℝ) / 2^k) < N := by
                          rw [hdist]; linarith
                        have key2 : ((⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ : ℝ) + 1) * ((N : ℝ) / 2^k) < u := by
                          rw [hdist]; linarith
                        refine ⟨k, ⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ + 1, ?_, ?_⟩
                        · have hlt : (((⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ + 1 : ℕ) : ℝ)) < (2:ℝ)^k := by
                            have : (((⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ + 1 : ℕ) : ℝ)) * ((N : ℝ) / 2^k) <
                                (2:ℝ)^k * ((N : ℝ) / 2^k) := by
                              push_cast; rw [h2k]; exact key1
                            exact lt_of_mul_lt_mul_right this hkpos.le
                          have : ⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ + 1 < 2^k := by exact_mod_cast hlt
                          exact this.le
                        · have hmem : (((⌊(t:ℝ) / ((N : ℝ) / 2^k)⌋₊ + 1 : ℕ) : ℝ≥0) * st k) ∈ Set.Ioo t u := by
                            constructor
                            · rw [← NNReal.coe_lt_coe, hpc]; exact hfl2'
                            · rw [← NNReal.coe_lt_coe, hpc]; exact key2
                          exact (hsub hmem).le
                    obtain ⟨cE, hcE⟩ : ∃ c : ℝ, ∀ z ∈ simplex C, ∀ t h : ℝ≥0,
                        ‖A (F z (t+h)) - A (F z t) - (h : ℝ) • V (F z t)‖ ≤ c * (h : ℝ)^2 :=
                      ⟨_, hF_cumulative_euler⟩
                    have hE1 := htend.eventually (hnoise (1/J) (by positivity))
                    have hE2 := htend.eventually (Filter.eventually_all.2 (fun n : Fin C =>
                      htransition_error (NetworkState J C (starRoutes J w)) Q
                        (fun b => A (empirical b) n.castSucc) η hη))
                    have h3t : Filter.Tendsto (fun x : ℝ => x * cE) (nhds 0) (nhds 0) := by
                      simpa using ((continuous_mul_right cE).tendsto 0)
                    have hE3 := htend.eventually (h3t.eventually (gt_mem_nhds hη))
                    have hEvbound : ∀ᶠ k in Filter.atTop, (P J).real (Ev k) ≤ D / J := by
                      filter_upwards [hE1, hE2, hE3] with k h1 h2 h3
                      let fl : Fin C → ℕ → RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)) → ℝ :=
                        fun n i ω => ∑ j : Fin i, (A (empirical (ω.1 (((j.val+1 : ℕ) : ℝ≥0) * st k))) n.castSucc -
                          ∑ b : NetworkState J C (starRoutes J w),
                            NormedSpace.exp (((N:ℝ)/2^k) • Q) (ω.1 ((j.val : ℝ≥0) * st k)) b *
                              A (empirical b) n.castSucc)
                      let E : Fin C → Set (RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w))) :=
                        fun n => {ω | ∃ i : ℕ, i ≤ 2^k ∧ r ≤ |fl n i ω|}
                      have hPE : ∀ n, (P J).real (E n) ≤
                          ((2^k : ℕ) : ℝ) * ((N:ℝ)/2^k) * ((w:ℝ)*(lam+C)/J + 1/J) / r^2 :=
                        fun n => h1 n (by positivity) (2^k) r hr
                      have hdet : ∀ ω : RBMSensitivity.Cadlag (NetworkState J C (starRoutes J w)),
                          (∀ n, ∀ i ≤ 2^k, |fl n i ω| < r) → ∀ i : ℕ, i ≤ 2^k →
                          dist (X J ω ((i : ℝ≥0) * st k)) (F (X J ω 0) ((i : ℝ≥0) * st k)) < δ/2 := by
                        intro ω hsmall i hi
                        have hkpos : 0 < (N:ℝ)/2^k := by positivity
                        have hstc : ((st k : ℝ≥0) : ℝ) = (N:ℝ)/2^k := rfl
                        let z0 := X J ω 0
                        have hz0 : z0 ∈ simplex C := hemp_simplex J hJpos (ω.1 0)
                        let p : ℕ → ℝ≥0 := fun j => (j : ℝ≥0) * st k
                        let y : ℕ → (Fin (C+1) → ℝ) := fun j => A (X J ω (p j))
                        let zz : ℕ → (Fin (C+1) → ℝ) := fun j => A (F z0 (p j))
                        let Mv : ℕ → (Fin (C+1) → ℝ) := fun j m =>
                          Fin.lastCases (motive := fun _ => ℝ) 0 (fun n => fl n j ω) m
                        have hysimp : ∀ j, X J ω (p j) ∈ simplex C := fun j => hemp_simplex J hJpos _
                        have hzsimp : ∀ j, F z0 (p j) ∈ simplex C := fun j => (hFsol z0 hz0).2.2.1 _
                        have hlastA : ∀ x ∈ simplex C, A x (Fin.last C) = 1 := by
                          intro x hx
                          change (∑ m ∈ Finset.univ.filter (fun m : Fin (C+1) => m.val ≤ (Fin.last C).val), x m) = 1
                          rw [Finset.filter_true_of_mem (fun m _ => Nat.le_of_lt_succ m.isLt)]
                          exact hx.2
                        have hHlast : ∀ x, H x (Fin.last C) = 0 := by intro x; simp [H, V]
                        have hHA : ∀ x, H (A x) = V x := fun x => by simp only [H, hAB]
                        have hp0 : p 0 = 0 := by simp [p]
                        have hy0 : y 0 = zz 0 := by
                          show A (X J ω (p 0)) = A (F z0 (p 0))
                          rw [hp0, (hFsol z0 hz0).2.1]
                        have hterm : ∀ n : Fin C, ∀ j : ℕ,
                            |((∑ b, NormedSpace.exp (((N:ℝ)/2^k) • Q) (ω.1 (p j)) b * A (empirical b) n.castSucc)
                                - y j n.castSucc) - ((N:ℝ)/2^k) * H (y j) n.castSucc
                              - ((zz (j+1) n.castSucc - zz j n.castSucc) - ((N:ℝ)/2^k) * H (zz j) n.castSucc)|
                              ≤ 3*η*((N:ℝ)/2^k) := by
                          intro n j
                          have e1 := h2 n (ω.1 (p j))
                          beta_reduce at e1
                          rw [abs_of_pos hkpos] at e1
                          have e2 := hDrift (ω.1 (p j)) n
                          have hrow : (∑ b, Q (ω.1 (p j)) b * (A (empirical b) n.castSucc -
                              A (empirical (ω.1 (p j))) n.castSucc)) =
                              ∑ b, Q (ω.1 (p j)) b * A (empirical b) n.castSucc := by
                            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
                            rw [show (∑ i, Q (ω.1 (p j)) i) = 0 from hgenerator_rowsum J _, zero_mul, sub_zero]
                          change |(∑ b, Q (ω.1 (p j)) b * (A (empirical b) n.castSucc -
                              A (empirical (ω.1 (p j))) n.castSucc)) - V (empirical (ω.1 (p j))) n.castSucc| < η at e2
                          rw [hrow] at e2
                          have e3 := hcE z0 hz0 (p j) (st k)
                          have hpj : p j + st k = p (j+1) := by
                            apply NNReal.eq
                            show ((j : ℝ≥0) : ℝ) * ((N:ℝ)/2^k) + (N:ℝ)/2^k = (((j+1 : ℕ) : ℝ≥0) : ℝ) * ((N:ℝ)/2^k)
                            push_cast; ring
                          rw [hpj, hstc] at e3
                          have e3' := (norm_le_pi_norm (A (F z0 (p (j+1))) - A (F z0 (p j)) -
                            ((N:ℝ)/2^k) • V (F z0 (p j))) n.castSucc).trans e3
                          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at e3'
                          have hHy : H (y j) = V (empirical (ω.1 (p j))) := hHA _
                          have hHz : H (zz j) = V (F z0 (p j)) := hHA _
                          rw [hHy, hHz]
                          have hcE' : cE * ((N:ℝ)/2^k)^2 ≤ η * ((N:ℝ)/2^k) := by
                            have := mul_le_mul_of_nonneg_left h3.le hkpos.le
                            nlinarith
                          have e2' : |((N:ℝ)/2^k) * (∑ b, Q (ω.1 (p j)) b * A (empirical b) n.castSucc) -
                              ((N:ℝ)/2^k) * V (empirical (ω.1 (p j))) n.castSucc| ≤ ((N:ℝ)/2^k) * η := by
                            rw [← mul_sub, abs_mul, abs_of_pos hkpos]
                            exact mul_le_mul_of_nonneg_left e2.le hkpos.le
                          have hyj : y j n.castSucc = A (empirical (ω.1 (p j))) n.castSucc := rfl
                          have hzj1 : zz (j+1) n.castSucc = A (F z0 (p (j+1))) n.castSucc := rfl
                          have hzj : zz j n.castSucc = A (F z0 (p j)) n.castSucc := rfl
                          rw [hyj, hzj1, hzj]
                          obtain ⟨a1, a2⟩ := abs_le.mp e1
                          obtain ⟨b1, b2⟩ := abs_le.mp e2'
                          obtain ⟨c1, c2⟩ := abs_le.mp (e3'.trans hcE')
                          rw [abs_le]
                          constructor <;> linarith
                        have hcomp : ∀ kk : ℕ, ∀ n : Fin C,
                            ((y kk - zz kk) - Mv kk - ((N:ℝ)/2^k) • ∑ j ∈ Finset.range kk, (H (y j) - H (zz j))) n.castSucc =
                            ∑ j ∈ Finset.range kk,
                              (((∑ b, NormedSpace.exp (((N:ℝ)/2^k) • Q) (ω.1 (p j)) b * A (empirical b) n.castSucc)
                                - y j n.castSucc) - ((N:ℝ)/2^k) * H (y j) n.castSucc
                              - ((zz (j+1) n.castSucc - zz j n.castSucc) - ((N:ℝ)/2^k) * H (zz j) n.castSucc)) := by
                          intro kk n
                          have hMv : Mv kk n.castSucc = ∑ j ∈ Finset.range kk, (y (j+1) n.castSucc -
                              ∑ b, NormedSpace.exp (((N:ℝ)/2^k) • Q) (ω.1 (p j)) b * A (empirical b) n.castSucc) := by
                            simp only [Mv, Fin.lastCases_castSucc, fl]
                            exact Fin.sum_univ_eq_sum_range (fun j => A (empirical (ω.1 (((j+1 : ℕ) : ℝ≥0) * st k))) n.castSucc -
                              ∑ b, NormedSpace.exp (((N:ℝ)/2^k) • Q) (ω.1 ((j : ℝ≥0) * st k)) b * A (empirical b) n.castSucc) kk
                          have hty := Finset.sum_range_sub (fun j => y j n.castSucc) kk
                          have htz := Finset.sum_range_sub (fun j => zz j n.castSucc) kk
                          have hy0' := congrFun hy0 n.castSucc
                          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hMv]
                          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hty htz ⊢
                          linarith
                        have hMb : ∀ kk ≤ i, ‖Mv kk‖ ≤ r := by
                          intro kk hkk
                          apply (pi_norm_le_iff_of_nonneg hr.le).2
                          intro m
                          rcases Fin.eq_castSucc_or_eq_last m with ⟨n, rfl⟩ | rfl
                          · simp only [Mv, Fin.lastCases_castSucc, Real.norm_eq_abs]
                            exact (hsmall n kk (hkk.trans hi)).le
                          · simp only [Mv, Fin.lastCases_last, norm_zero]
                            exact hr.le
                        have hv : ∀ j < i, ‖H (y j) - H (zz j)‖ ≤ (K:ℝ) * ‖y j - zz j‖ := by
                          intro j _
                          have := hK.dist_le_mul (y j) (hAbound _ (hysimp j)) (zz j) (hAbound _ (hzsimp j))
                          simpa only [dist_eq_norm] using this
                        have hErr : ∀ kk ≤ i, ‖(y kk - zz kk) - Mv kk - ((N:ℝ)/2^k) • ∑ j ∈ Finset.range kk, (H (y j) - H (zz j))‖ ≤
                            (kk:ℝ) * ((N:ℝ)/2^k) * (3*η) := by
                          intro kk _
                          apply (pi_norm_le_iff_of_nonneg (by positivity)).2
                          intro m
                          rcases Fin.eq_castSucc_or_eq_last m with ⟨n, rfl⟩ | rfl
                          · rw [Real.norm_eq_abs, hcomp kk n]
                            calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
                              _ ≤ ∑ j ∈ Finset.range kk, 3*η*((N:ℝ)/2^k) := Finset.sum_le_sum (fun j _ => hterm n j)
                              _ = (kk:ℝ) * ((N:ℝ)/2^k) * (3*η) := by
                                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
                          · have h0 : ((y kk - zz kk) - Mv kk - ((N:ℝ)/2^k) • ∑ j ∈ Finset.range kk, (H (y j) - H (zz j)))
                                (Fin.last C) = 0 := by
                              simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, hHlast, sub_self,
                                Finset.sum_const_zero, smul_zero, Mv, Fin.lastCases_last]
                              show A (X J ω (p kk)) (Fin.last C) - A (F z0 (p kk)) (Fin.last C) - 0 - 0 = 0
                              rw [hlastA _ (hysimp kk), hlastA _ (hzsimp kk)]
                              ring
                            rw [h0, norm_zero]; positivity
                        have hg := hgrid_gronwall (Fin (C+1) → ℝ) y zz Mv H i r ((N:ℝ)/2^k) K (3*η)
                          hr.le hkpos.le K.2 (by positivity) hMb hv hErr
                        have hih : (i:ℝ) * ((N:ℝ)/2^k) ≤ N := by
                          have h1 : (i:ℝ) ≤ 2^k := by exact_mod_cast hi
                          calc (i:ℝ) * ((N:ℝ)/2^k) ≤ 2^k * ((N:ℝ)/2^k) := by gcongr
                            _ = N := by field_simp
                        have hexp : Real.exp (((N:ℝ)/2^k) * K * i) ≤ Real.exp (K * N) := by
                          apply Real.exp_le_exp.2
                          have := mul_le_mul_of_nonneg_left hih K.2
                          nlinarith
                        have h3η : (i:ℝ) * ((N:ℝ)/2^k) * (3*η) ≤ r := by
                          have he : 3*η*(N+1) = r := by simp only [η]; field_simp
                          have := mul_le_mul_of_nonneg_right hih (by positivity : (0:ℝ) ≤ 3*η)
                          nlinarith
                        have hyz : ‖y i - zz i‖ ≤ 2*r*Real.exp (K*N) := by
                          calc ‖y i - zz i‖ ≤ (r + (i:ℝ) * ((N:ℝ)/2^k) * (3*η)) * Real.exp (((N:ℝ)/2^k) * K * i) := hg
                            _ ≤ (2*r) * Real.exp (K*N) := by
                              apply mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
                        have hdist : dist (X J ω (p i)) (F z0 (p i)) ≤
                            ‖(B.symm : (Fin (C+1) → ℝ) →L[ℝ] (Fin (C+1) → ℝ))‖ * ‖y i - zz i‖ := by
                          rw [dist_eq_norm]
                          have : X J ω (p i) - F z0 (p i) = B.symm (y i - zz i) := by
                            simp only [y, zz, map_sub, hAB]
                          rw [this]
                          exact (B.symm : (Fin (C+1) → ℝ) →L[ℝ] (Fin (C+1) → ℝ)).le_opNorm _
                        have hre : r * Real.exp (K*N) =
                            δ / (4 * (‖(B.symm : (Fin (C+1) → ℝ) →L[ℝ] (Fin (C+1) → ℝ))‖ + 1)) := by
                          simp only [r]; field_simp
                        have hBn := norm_nonneg (B.symm : (Fin (C+1) → ℝ) →L[ℝ] (Fin (C+1) → ℝ))
                        have hfin : ‖(B.symm : (Fin (C+1) → ℝ) →L[ℝ] (Fin (C+1) → ℝ))‖ * (2*r*Real.exp (K*N)) < δ/2 := by
                          rw [mul_assoc 2 r, hre]
                          rw [show ‖(B.symm : (Fin (C+1) → ℝ) →L[ℝ] (Fin (C+1) → ℝ))‖ *
                              (2 * (δ / (4 * (‖(B.symm : (Fin (C+1) → ℝ) →L[ℝ] (Fin (C+1) → ℝ))‖ + 1)))) =
                              δ/2 * (‖(B.symm : (Fin (C+1) → ℝ) →L[ℝ] (Fin (C+1) → ℝ))‖ /
                                (‖(B.symm : (Fin (C+1) → ℝ) →L[ℝ] (Fin (C+1) → ℝ))‖ + 1)) by
                            field_simp; ring]
                          apply mul_lt_of_lt_one_right (by linarith)
                          rw [div_lt_one (by positivity)]
                          linarith
                        calc dist (X J ω ((i : ℝ≥0) * st k)) (F (X J ω 0) ((i : ℝ≥0) * st k))
                            = dist (X J ω (p i)) (F z0 (p i)) := rfl
                          _ ≤ _ := hdist
                          _ ≤ ‖(B.symm : (Fin (C+1) → ℝ) →L[ℝ] (Fin (C+1) → ℝ))‖ * (2*r*Real.exp (K*N)) :=
                            mul_le_mul_of_nonneg_left hyz hBn
                          _ < δ/2 := hfin
                      have hsubE : Ev k ⊆ ⋃ n, E n := by
                        intro ω hω
                        by_contra hnot
                        simp only [Set.mem_iUnion, not_exists] at hnot
                        have hsmall : ∀ n, ∀ i ≤ 2^k, |fl n i ω| < r := by
                          intro n i hi
                          by_contra hc
                          exact hnot n ⟨i, hi, le_of_not_gt hc⟩
                        obtain ⟨i, hi, hd⟩ := hω
                        exact absurd hd (not_le.2 (hdet ω hsmall i hi))
                      calc (P J).real (Ev k) ≤ (P J).real (⋃ n, E n) := measureReal_mono hsubE
                        _ ≤ ∑ n, (P J).real (E n) := measureReal_iUnion_fintype_le _
                        _ ≤ ∑ n : Fin C, (((2^k : ℕ) : ℝ) * ((N:ℝ)/2^k) * ((w:ℝ)*(lam+C)/J + 1/J) / r^2) :=
                          Finset.sum_le_sum (fun n _ => hPE n)
                        _ = D / J := by
                          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                          have hJr : (0:ℝ) < J := by exact_mod_cast hJpos
                          simp only [D]
                          push_cast
                          field_simp
                    have hU : P J (⋃ k, Ev k) ≤ ENNReal.ofReal (D / J) := by
                      rw [hEvmono.measure_iUnion]
                      apply iSup_le
                      intro k
                      obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.1 hEvbound
                      calc P J (Ev k) ≤ P J (Ev (max k k0)) := measure_mono (hEvmono (le_max_left k k0))
                        _ = ENNReal.ofReal ((P J).real (Ev (max k k0))) :=
                          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
                        _ ≤ ENNReal.ofReal (D / J) := ENNReal.ofReal_le_ofReal (hk0 _ (le_max_right _ _))
                    rw [measureReal_def]
                    exact ENNReal.toReal_le_of_le_ofReal hDJ ((measure_mono hbadsub).trans hU)
                  have hlim : Filter.Tendsto (fun J : ℕ => D / J) Filter.atTop (nhds 0) :=
                    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
                  exact squeeze_zero' (Filter.Eventually.of_forall (fun J => measureReal_nonneg)) hbound hlim
