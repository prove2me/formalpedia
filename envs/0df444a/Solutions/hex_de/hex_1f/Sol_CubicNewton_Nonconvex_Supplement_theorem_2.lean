-- Prove2me | solution 1 for CubicNewton.Nonconvex.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:21.67143+00:00
-- url     : https://prove2.me/submissions/9dac6d0b-307c-4b57-aea9-72106417d8c7

import Mathlib
import Definitions.hex_5d.hex_b3.Def_CubicNewton_Shared_IsCubicNewtonRun

open Filter Topology
open scoped RealInnerProductSpace

open CubicNewton

/-- Nesterov–Polyak 2006, Theorem 2, p. 185. Standing assumptions of Section 2 and Assumption 1;
`x 0 = x₀, x 1, …` is a run of method (3.3) with `0 < L₀ ≤ L`. If for some `i ≥ 0` the level
set `L(f(x_i)) = {y : f(y) ≤ f(x_i)}` is bounded, then `f(x_i)` converges to a limit `f*`, the
set `X*` of limit points (cluster points) of the sequence is nonempty and connected, and every
`x* ∈ X*` satisfies `f(x*) = f*`, `f′(x*) = 0` and `f″(x*) ⪰ 0`. -/
theorem solution {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (L : ℝ)
    (hF_closed : IsClosed F) (hF_convex : Convex ℝ F)
    (hf : ∀ x ∈ F, HasGradientWithinAt f (g x) F x) (hg : ∀ x ∈ F, HasFDerivWithinAt g (H x) F x)
    (hL : 0 < L) (hLip : ∀ x ∈ F, ∀ y ∈ F, ‖H x - H y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ interior F)
    (hlevel : {x | f x ≤ f x₀} ⊆ interior F)
    (L₀ : ℝ) (hL₀ : 0 < L₀) (hL₀L : L₀ ≤ L)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (M : ℕ → ℝ)
    (hrun : CubicNewton.Shared.IsCubicNewtonRun f g H L₀ L x₀ x M)
    (hbdd : ∃ i, Bornology.IsBounded {y | f y ≤ f (x i)}) :
    ∃ fstar : ℝ, Tendsto (fun i => f (x i)) atTop (𝓝 fstar) ∧
      {p | MapClusterPt p atTop x}.Nonempty ∧
      IsConnected {p | MapClusterPt p atTop x} ∧
      ∀ p ∈ {p | MapClusterPt p atTop x},
        f p = fstar ∧ g p = 0 ∧ ∀ w : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪H p w, w⟫ := by
          classical
          obtain ⟨i, hi⟩ := hbdd
          have hm : ∀ k y, CubicNewton.Shared.cubicModel g H (M k) (x k) y
              = ⟪g (x k), y - x k⟫ + (1/2) * ⟪H (x k) (y - x k), y - x k⟫ + M k / 6 * ‖y - x k‖^3 :=
            fun k y => rfl
          have hA1 : ∀ k y, f (x (k+1)) ≤ f (x k) + CubicNewton.Shared.cubicModel g H (M k) (x k) y :=
            fun k y => (hrun.accept k).trans (by linarith [hrun.step k y])
          have hdec : ∀ k, f (x (k+1)) ≤ f (x k) := by
            intro k; have := hA1 k (x k); rw [hm] at this; simpa using this
          have hanti : Antitone (fun k => f (x k)) := antitone_nat_of_succ_le hdec
          have hM : ∀ k, L₀ ≤ M k ∧ M k ≤ 2 * L := fun k => hrun.param_mem k
          have hline : ∀ k (t : ℝ), CubicNewton.Shared.cubicModel g H (M k) (x k)
              (x k + t • (x (k+1) - x k)) = t * ⟪g (x k), x (k+1) - x k⟫
                + t^2/2 * ⟪H (x k) (x (k+1) - x k), x (k+1) - x k⟫
                + M k / 6 * |t|^3 * ‖x (k+1) - x k‖^3 := by
            intro k t
            rw [hm, add_sub_cancel_left, map_smul, inner_smul_right, inner_smul_left, inner_smul_right,
              norm_smul, Real.norm_eq_abs]
            simp only [conj_trivial]
            ring
          have hA3 : ∀ k, L₀ / 36 * ‖x (k+1) - x k‖^3 ≤ f (x k) - f (x (k+1)) := by
            intro k
            have h1 := hrun.step k (x k + (1/2:ℝ) • (x (k+1) - x k))
            have h2 := hrun.step k (x k + (-1:ℝ) • (x (k+1) - x k))
            have hacc := hrun.accept k
            have e0 : CubicNewton.Shared.cubicModel g H (M k) (x k) (x (k+1))
                = CubicNewton.Shared.cubicModel g H (M k) (x k) (x k + (1:ℝ) • (x (k+1) - x k)) := by
              congr 1; simp
            rw [e0, hline] at h1 h2 hacc
            rw [hline] at h1 h2
            norm_num at h1 h2 hacc
            have hr3 : 0 ≤ ‖x (k+1) - x k‖^3 := by positivity
            have := mul_le_mul_of_nonneg_right (hM k).1 hr3
            nlinarith
          have hle0 : ∀ k, f (x k) ≤ f x₀ := by
            intro k; have := hanti (Nat.zero_le k); simp only at this; rw [hrun.init] at this; exact this
          have hFk : ∀ k, x k ∈ F := fun k => interior_subset (hlevel (hle0 k))
          set S := {y | f y ≤ f (x i)} with hSdef
          have hSF : S ⊆ F := fun y hy => interior_subset (hlevel (le_trans hy (hle0 i)))
          set K := closure S with hKdef
          have hKc : IsCompact K := hi.isCompact_closure
          have hKF : K ⊆ F := closure_minimal hSF hF_closed
          have hxK : ∀ k, i ≤ k → x k ∈ K := fun k hk => subset_closure (show f (x k) ≤ f (x i) from hanti hk)
          have hevK : ∀ᶠ k in atTop, x k ∈ K := eventually_atTop.2 ⟨i, hxK⟩
          have hfcont : ∀ y ∈ F, ContinuousWithinAt f F y :=
            fun y hy => (hf y hy).hasFDerivWithinAt.continuousWithinAt
          have hgcont : ∀ y ∈ F, ContinuousWithinAt g F y :=
            fun y hy => (hg y hy).continuousWithinAt
          have hfK : ContinuousOn f K := fun y hy => (hfcont y (hKF hy)).mono hKF
          obtain ⟨m0, hm0⟩ := hKc.bddBelow_image hfK
          have hbddb : BddBelow (Set.range (fun k => f (x k))) := by
            refine ⟨m0, ?_⟩
            rintro _ ⟨k, rfl⟩
            have h1 : m0 ≤ f (x (max k i)) := hm0 ⟨x (max k i), hxK _ (le_max_right _ _), rfl⟩
            exact h1.trans (hanti (le_max_left _ _))
          set fstar := ⨅ k, f (x k) with hfstar
          have hT : Tendsto (fun k => f (x k)) atTop (𝓝 fstar) := tendsto_atTop_ciInf hanti hbddb
          have hT1 : Tendsto (fun k => f (x (k+1))) atTop (𝓝 fstar) :=
            (tendsto_add_atTop_iff_nat 1).2 hT
          have hclus : ∀ K' : Set (EuclideanSpace ℝ (Fin n)), IsCompact K' →
              (∃ᶠ k in atTop, x k ∈ K') → ∃ q ∈ K', MapClusterPt q atTop x := by
            intro K' hK' hfr
            have hnb : (atTop ⊓ 𝓟 {k | x k ∈ K'}).NeBot := Filter.frequently_iff_neBot.1 hfr
            have hle : map x (atTop ⊓ 𝓟 {k | x k ∈ K'}) ≤ 𝓟 K' := by
              have ht : Tendsto x (atTop ⊓ 𝓟 {k | x k ∈ K'}) (𝓟 K') :=
                tendsto_principal.2 (mem_inf_of_right (fun k hk => hk))
              exact ht
            obtain ⟨q, hq, hcl⟩ := hK'.exists_clusterPt hle
            exact ⟨q, hq, hcl.mono (map_mono inf_le_left)⟩
          have hCK : ∀ p, MapClusterPt p atTop x → p ∈ K := by
            intro p hp
            by_contra hpK
            have := (mapClusterPt_iff_frequently.1 hp) Kᶜ (isClosed_closure.isOpen_compl.mem_nhds hpK)
            obtain ⟨k, hk1, hk2⟩ := (this.and_eventually hevK).exists
            exact hk1 hk2
          -- decrease differences tend to zero
          have hdiff : Tendsto (fun k => f (x k) - f (x (k+1))) atTop (𝓝 0) := by
            have := hT.sub hT1; simpa using this
          have hr : ∀ ε > 0, ∀ᶠ k in atTop, ‖x (k+1) - x k‖ < ε := by
            intro ε hε
            have hpos : 0 < L₀ / 36 * ε^3 := by positivity
            filter_upwards [hdiff.eventually (gt_mem_nhds hpos)] with k hk
            have h3 := hA3 k
            have : ‖x (k+1) - x k‖^3 < ε^3 := by
              by_contra hc; replace hc := not_lt.1 hc
              have := mul_le_mul_of_nonneg_left hc (show 0 ≤ L₀ / 36 by positivity)
              linarith
            exact lt_of_pow_lt_pow_left₀ 3 hε.le this
          have hprop : ∀ p, MapClusterPt p atTop x →
              f p = fstar ∧ g p = 0 ∧ ∀ w : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪H p w, w⟫ := by
            intro p hp
            have hpF : p ∈ F := hKF (hCK p hp)
            obtain ⟨ψ, hψ, hlim⟩ := hp.tendsto_subseq
            have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
            have hlimW : Tendsto (fun k => x (ψ k)) atTop (𝓝[F] p) :=
              tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall (fun k => hFk _)⟩
            have hfl : Tendsto (fun k => f (x (ψ k))) atTop (𝓝 (f p)) := (hfcont p hpF).tendsto.comp hlimW
            have hfp : f p = fstar := tendsto_nhds_unique hfl (hT.comp hψt)
            have hgl : Tendsto (fun k => g (x (ψ k))) atTop (𝓝 (g p)) := (hgcont p hpF).tendsto.comp hlimW
            have hHl : Tendsto (fun k => H (x (ψ k))) atTop (𝓝 (H p)) := by
              rw [tendsto_iff_norm_sub_tendsto_zero]
              have h0 : Tendsto (fun k => L * ‖x (ψ k) - p‖) atTop (𝓝 0) := by
                have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul L
                simpa using this
              exact squeeze_zero (fun k => norm_nonneg _) (fun k => hLip _ (hFk _) _ hpF) h0
            have hphi : ∀ h : EuclideanSpace ℝ (Fin n),
                0 ≤ ⟪g p, h⟫ + 1/2 * ⟪H p h, h⟫ + L/3 * ‖h‖^3 := by
              intro h
              have hu : Tendsto (fun k => f (x (ψ k + 1)) - f (x (ψ k))) atTop (𝓝 0) := by
                have := (hT1.comp hψt).sub (hT.comp hψt)
                simpa using this
              have hv : Tendsto (fun k => ⟪g (x (ψ k)), h⟫ + 1/2 * ⟪H (x (ψ k)) h, h⟫ + L/3 * ‖h‖^3)
                  atTop (𝓝 (⟪g p, h⟫ + 1/2 * ⟪H p h, h⟫ + L/3 * ‖h‖^3)) := by
                have hHh : Tendsto (fun k => H (x (ψ k)) h) atTop (𝓝 (H p h)) :=
                  ((ContinuousLinearMap.apply ℝ _ h).continuous.tendsto _).comp hHl
                exact ((hgl.inner tendsto_const_nhds).add
                  ((hHh.inner tendsto_const_nhds).const_mul _)).add tendsto_const_nhds
              refine le_of_tendsto_of_tendsto' hu hv (fun k => ?_)
              have h1 := hA1 (ψ k) (x (ψ k) + h)
              rw [hm, add_sub_cancel_left] at h1
              have h3 : M (ψ k) / 6 * ‖h‖^3 ≤ L / 3 * ‖h‖^3 := by
                have := (hM (ψ k)).2
                have : 0 ≤ ‖h‖^3 := by positivity
                nlinarith
              linarith
            have hscale : ∀ w : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
                0 ≤ t * ⟪g p, w⟫ + t^2 * (1/2 * ⟪H p w, w⟫) + t^3 * (L/3 * ‖w‖^3) := by
              intro w t ht
              have := hphi (t • w)
              rw [map_smul, inner_smul_right, inner_smul_left, inner_smul_right, norm_smul,
                Real.norm_eq_abs, abs_of_pos ht] at this
              simp only [conj_trivial] at this
              nlinarith [this]
            have hgw : ∀ w : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪g p, w⟫ := by
              intro w
              have hc : Continuous (fun t : ℝ => ⟪g p, w⟫ + t * (1/2 * ⟪H p w, w⟫) + t^2 * (L/3 * ‖w‖^3)) := by
                fun_prop
              have hlim0 : Tendsto (fun t : ℝ => ⟪g p, w⟫ + t * (1/2 * ⟪H p w, w⟫) + t^2 * (L/3 * ‖w‖^3))
                  (𝓝[>] 0) (𝓝 ⟪g p, w⟫) := by
                have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
                simpa using this
              refine ge_of_tendsto hlim0 (eventually_nhdsWithin_of_forall (fun t ht => ?_))
              have h := hscale w t ht
              have ht' : (0:ℝ) < t := ht
              have : t * 0 ≤ t * (⟪g p, w⟫ + t * (1/2 * ⟪H p w, w⟫) + t^2 * (L/3 * ‖w‖^3)) := by
                nlinarith
              exact le_of_mul_le_mul_left this ht'
            have hg0 : g p = 0 := by
              have := hgw (-(g p))
              rw [inner_neg_right, real_inner_self_eq_norm_sq] at this
              have : ‖g p‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
              simpa using this
            refine ⟨hfp, hg0, fun w => ?_⟩
            have hc : Continuous (fun t : ℝ => (1/2 * ⟪H p w, w⟫) + t * (L/3 * ‖w‖^3)) := by
              fun_prop
            have hlim0 : Tendsto (fun t : ℝ => (1/2 * ⟪H p w, w⟫) + t * (L/3 * ‖w‖^3))
                (𝓝[>] 0) (𝓝 (1/2 * ⟪H p w, w⟫)) := by
              have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
              simpa using this
            have : 0 ≤ 1/2 * ⟪H p w, w⟫ := by
              refine ge_of_tendsto hlim0 (eventually_nhdsWithin_of_forall (fun t ht => ?_))
              have h := hscale w t ht
              rw [hg0, inner_zero_left] at h
              have ht' : (0:ℝ) < t := ht
              have ht2 : (0:ℝ) < t^2 := by positivity
              have : t^2 * 0 ≤ t^2 * ((1/2 * ⟪H p w, w⟫) + t * (L/3 * ‖w‖^3)) := by
                nlinarith
              exact le_of_mul_le_mul_left this ht2
            linarith
          have hne : {p | MapClusterPt p atTop x}.Nonempty := by
            obtain ⟨q, -, hq⟩ := hclus K hKc hevK.frequently
            exact ⟨q, hq⟩
          have hconn : IsPreconnected {p | MapClusterPt p atTop x} := by
            rw [isPreconnected_closed_iff]
            intro t t' ht ht' hsub ⟨a, haC, hat⟩ ⟨b, hbC, hbt'⟩
            by_contra hne'
            rw [Set.not_nonempty_iff_eq_empty] at hne'
            have hCclosed : IsClosed {p | MapClusterPt p atTop x} := isClosed_setOf_clusterPt
            have hAc : IsCompact ({p | MapClusterPt p atTop x} ∩ t) :=
              hKc.of_isClosed_subset (hCclosed.inter ht) (fun y hy => hCK y hy.1)
            have hdisj : Disjoint ({p | MapClusterPt p atTop x} ∩ t) ({p | MapClusterPt p atTop x} ∩ t') := by
              rw [Set.disjoint_iff_inter_eq_empty, ← hne']
              ext y; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
            obtain ⟨δ, hδ, hδd⟩ := hdisj.exists_thickenings hAc (hCclosed.inter ht')
            set U := Metric.thickening (δ/2) ({p | MapClusterPt p atTop x} ∩ t) with hU
            set V := Metric.thickening (δ/2) ({p | MapClusterPt p atTop x} ∩ t') with hV
            have hUo : IsOpen U := Metric.isOpen_thickening
            have hVo : IsOpen V := Metric.isOpen_thickening
            have hUδ : U ⊆ Metric.thickening δ ({p | MapClusterPt p atTop x} ∩ t) :=
              Metric.thickening_mono (by linarith) _
            have hVδ : V ⊆ Metric.thickening δ ({p | MapClusterPt p atTop x} ∩ t') :=
              Metric.thickening_mono (by linarith) _
            have hUV : ∀ y, y ∈ U → y ∈ V → False := fun y hu hv =>
              Set.disjoint_left.1 hδd (hUδ hu) (hVδ hv)
            have hev : ∀ᶠ k in atTop, x k ∈ U ∪ V := by
              by_contra hcon
              rw [Filter.not_eventually] at hcon
              have hfr : ∃ᶠ k in atTop, x k ∈ K \ (U ∪ V) :=
                (hcon.and_eventually hevK).mono (fun k hk => ⟨hk.2, hk.1⟩)
              obtain ⟨q, hqK', hq⟩ := hclus (K \ (U ∪ V)) (hKc.diff (hUo.union hVo)) hfr
              rcases hsub hq with hqt | hqt'
              · exact hqK'.2 (Or.inl (Metric.self_subset_thickening (by linarith) _ ⟨hq, hqt⟩))
              · exact hqK'.2 (Or.inr (Metric.self_subset_thickening (by linarith) _ ⟨hq, hqt'⟩))
            have hev1 : ∀ᶠ k in atTop, x (k+1) ∈ U ∪ V := by
              obtain ⟨N, hN⟩ := eventually_atTop.1 hev
              exact eventually_atTop.2 ⟨N, fun k hk => hN (k+1) (by omega)⟩
            have hstep : ∀ᶠ k in atTop, x k ∈ U → x (k+1) ∈ U := by
              filter_upwards [hev1, hr (δ/2) (by linarith)] with k hk1 hkr
              intro hkU
              rcases hk1 with h | h
              · exact h
              exfalso
              obtain ⟨z, hz, hdz⟩ := Metric.mem_thickening_iff.1 h
              have hd : dist (x k) z < δ := by
                have h1 := dist_triangle (x k) (x (k+1)) z
                have h2 : dist (x k) (x (k+1)) = ‖x (k+1) - x k‖ := by
                  rw [dist_comm, dist_eq_norm]
                linarith
              exact Set.disjoint_left.1 hδd (hUδ hkU) (Metric.mem_thickening_iff.2 ⟨z, hz, hd⟩)
            obtain ⟨N, hN⟩ := eventually_atTop.1 hstep
            have hfrU : ∃ᶠ k in atTop, x k ∈ U := (mapClusterPt_iff_frequently.1 haC) U
              (hUo.mem_nhds (Metric.self_subset_thickening (by linarith) _ ⟨haC, hat⟩))
            have hfrV : ∃ᶠ k in atTop, x k ∈ V := (mapClusterPt_iff_frequently.1 hbC) V
              (hVo.mem_nhds (Metric.self_subset_thickening (by linarith) _ ⟨hbC, hbt'⟩))
            obtain ⟨k₀, hk₀N, hk₀U⟩ := (frequently_atTop.1 hfrU) N
            have hall : ∀ j, x (k₀ + j) ∈ U := by
              intro j
              induction j with
              | zero => simpa using hk₀U
              | succ j ih => exact hN (k₀ + j) (by omega) ih
            obtain ⟨k₁, hk₁, hk₁V⟩ := (frequently_atTop.1 hfrV) k₀
            have := hall (k₁ - k₀)
            rw [Nat.add_sub_cancel' hk₁] at this
            exact hUV _ this hk₁V
          exact ⟨fstar, hT, hne, ⟨hne, hconn⟩, fun p hp => hprop p hp⟩
