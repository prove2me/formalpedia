-- Prove2me | solution 1 for CarbonPricingTraffic.equilibrium_loads_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:35.751627+00:00
-- url     : https://prove2.me/submissions/93afe4ac-10c2-4271-b582-551240dec1f8

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_11.hex_4a.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique


namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

namespace CarbonPricingTraffic.LCont

open PANetwork Filter Topology

variable {N : PANetwork}

theorem load_continuous (e : Fin N.nE) : Continuous fun x : N.PFlow => N.load x e :=
  continuous_finsetSum _ fun ip _ => by
    by_cases h : e ∈ ip.2.1
    · simp only [h, if_true]; exact continuous_apply ip
    · simp only [h, if_false]; exact continuous_const

theorem tau_contOn (hN : N.WellFormed) : ContinuousOn N.tau (N.toInst hN).feasible := by
  refine continuousOn_pi.2 fun ip => ?_
  simp only [PANetwork.tau]
  refine continuousOn_list_sum _ fun e _ => ?_
  refine (hN.2.2.2.2.2.2.1 e).comp (load_continuous e).continuousOn fun x hx => ?_
  show 0 ≤ N.load x e
  exact Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx.1 _, le_refl _]

/-- The graph of `λ ↦ WE(λ)` is closed. -/
theorem graph_limit (hN : N.WellFormed) {s : ℕ → ℝ} {t : ℝ} {x : ℕ → N.PFlow} {x0 : N.PFlow}
    (hx : ∀ n, x n ∈ N.WEq hN (s n)) (hst : Tendsto s atTop (𝓝 t)) (hx0 : x0 ∈ (N.toInst hN).feasible)
    (hlim : Tendsto x atTop (𝓝 x0)) : x0 ∈ N.WEq hN t := by
  have htau := Aux.tendsto_on (tau_contOn hN) (fun n => (hx n).1) hx0 hlim
  have hc : ∀ ip, Tendsto (fun n => Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt)
      (fun _ => s n) (x n) ip) atTop
      (𝓝 (Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x0 ip)) := by
    intro ip
    simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
    exact (((continuous_apply ip).tendsto _).comp htau).add (hst.mul tendsto_const_nhds)
  refine ⟨hx0, fun i p q hp => ?_⟩
  have hev : ∀ᶠ n in atTop, 0 < x n ⟨i, p⟩ :=
    (((continuous_apply _).tendsto _).comp hlim).eventually (eventually_gt_nhds hp)
  exact le_of_tendsto_of_tendsto (hc ⟨i, p⟩) (hc ⟨i, q⟩)
    (hev.mono fun n hn => (hx n).2 i p q hn)

/-- Sequential form: along prices `v n ≥ 0` tending to `t`, the equilibrium loads converge. -/
theorem seq_tendsto (hN : N.WellFormed) (ℓ : ℝ → Fin N.nE → ℝ)
    (hℓ : ∀ s, 0 ≤ s → ∃ y ∈ N.WEq hN s, ∀ e, N.load y e = ℓ s e) {t : ℝ} (ht : 0 ≤ t)
    {v : ℕ → ℝ} (hv0 : ∀ n, 0 ≤ v n) (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n => ℓ (v n)) atTop (𝓝 (ℓ t)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  choose y hy hyl using fun n => hℓ (v (ns n)) (hv0 _)
  obtain ⟨x0, hx0, φ, hφ, hlim⟩ :=
    (Aux.feasible_compact (N.toInst hN)).tendsto_subseq fun n => (hy n).1
  have hw : Tendsto (fun n => v (ns (φ n))) atTop (𝓝 t) :=
    (hv.comp hns).comp hφ.tendsto_atTop
  have hx0W : x0 ∈ N.WEq hN t := graph_limit hN (fun n => hy (φ n)) hw hx0 hlim
  obtain ⟨yt, hyt, hytl⟩ := hℓ t ht
  have huniq := (equilibrium_edge_loads_unique N hN t ht x0 yt hx0W hyt).1
  refine ⟨φ, tendsto_pi_nhds.2 fun e => ?_⟩
  have h1 : Tendsto (fun n => N.load (y (φ n)) e) atTop (𝓝 (N.load x0 e)) :=
    ((load_continuous e).tendsto x0).comp hlim
  rw [huniq e, hytl e] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp, hyl]

end CarbonPricingTraffic.LCont

open CarbonPricingTraffic CarbonPricingTraffic.LCont Filter Topology in
theorem solution (N : PANetwork) (hN : N.WellFormed) (ℓ : ℝ → Fin N.nE → ℝ)
    (hℓ : ∀ s, 0 ≤ s → ∃ y ∈ N.WEq hN s, ∀ e, N.load y e = ℓ s e) :
    ContinuousOn ℓ (Set.Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
  have hv : Tendsto (fun n => max (u n) 0) atTop (𝓝 t) := by
    have := hu1.max (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [max_eq_left (show (0 : ℝ) ≤ t from ht)] at this
  refine (seq_tendsto hN ℓ hℓ ht (fun n => le_max_right _ _) hv).congr' ?_
  filter_upwards [hu2] with n hn
  simp only [Function.comp, max_eq_left (show (0 : ℝ) ≤ u n from hn)]
