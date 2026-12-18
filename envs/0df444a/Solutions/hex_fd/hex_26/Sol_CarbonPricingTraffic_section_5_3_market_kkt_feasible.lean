-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_kkt_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:17:42.833186+00:00
-- url     : https://prove2.me/submissions/72f92474-8f81-4220-ab2f-8ab5915a4759

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_b2.hex_0a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_feasible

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

namespace CarbonPricingTraffic.Aux2

open Inst

/-- Lemma 3.1 (one direction): a minimizer of `⟨c, ·⟩` over `F` uses only cheapest paths. -/
lemma vi_wardrop (N : Inst) (c : N.Flow) (x : N.Flow) (hx : x ∈ N.feasible)
    (hmin : ∀ z ∈ N.feasible, ∑ ip, c ip * x ip ≤ ∑ ip, c ip * z ip)
    (i : N.I) (p q : N.P i) (hp : 0 < x ⟨i, p⟩) : c ⟨i, p⟩ ≤ c ⟨i, q⟩ := by
  classical
  by_cases hpq : p = q
  · subst hpq; exact le_refl _
  set t := x ⟨i, p⟩
  let δ : N.Flow := Pi.single (⟨i, q⟩ : N.Path) 1 - Pi.single (⟨i, p⟩ : N.Path) 1
  let z : N.Flow := x + t • δ
  have hne : (⟨i, q⟩ : N.Path) ≠ ⟨i, p⟩ := fun h => hpq (sigma_mk_injective h).symm
  have hzF : z ∈ N.feasible := by
    refine ⟨fun k => ?_, fun i' => ?_⟩
    · simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hk1 : k = ⟨i, q⟩
      · subst hk1; simp [Pi.single_apply, hne]; linarith [hx.1 ⟨i, q⟩]
      · by_cases hk2 : k = ⟨i, p⟩
        · subst hk2; simp [hne.symm, t]
        · simp [Pi.single_apply, hk1, hk2]; exact hx.1 k
    · simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hx.2 i']
      have h : ∀ r : N.P i, ∑ p' : N.P i', t * ((Pi.single (⟨i, r⟩ : N.Path) (1 : ℝ) : N.Flow) ⟨i', p'⟩) =
          if i' = i then t else 0 := by
        intro r
        by_cases hi : i' = i
        · subst hi; simp [Pi.single_apply, sigma_mk_injective.eq_iff]
        · simp [Pi.single_apply, hi]
      rw [h q, h p]; ring
  have := hmin z hzF
  have hcz : ∑ ip, c ip * z ip = ∑ ip, c ip * x ip + t * (c ⟨i, q⟩ - c ⟨i, p⟩) := by
    simp only [z, δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    simp [Pi.single_apply, mul_comm]
  rw [hcz] at this
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg hp (sub_neg.2 hc)
  linarith

end CarbonPricingTraffic.Aux2

namespace CarbonPricingTraffic.Pot

open Filter Topology Set
open Classical

variable {ι : Type} [Fintype ι]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma grad_apply (Φ : (ι → ℝ) → ℝ) (c : ι → ℝ) (x : ι → ℝ)
    (h : ∀ a, fderivWithin ℝ Φ (Set.Ici 0) x (Pi.single a 1) = c a) (d : ι → ℝ) :
    fderivWithin ℝ Φ (Set.Ici 0) x d = ∑ a, c a * d a := by
  have : d = ∑ a, d a • (Pi.single a (1:ℝ) : ι → ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [this]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, h, smul_eq_mul, mul_comm]

lemma line_mem {x z : ι → ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ x + t • (z - x) := by
  intro k
  have h1 := hx k; have h2 := hz k
  simp only [Pi.zero_apply] at h1 h2
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  nlinarith

lemma slope_tendsto (Φ : (ι → ℝ) → ℝ) (hd : DifferentiableOn ℝ Φ (Set.Ici 0)) {x z : ι → ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) :
    Tendsto (fun t => (Φ (x + t • (z - x)) - Φ x) / t) (𝓝[>] 0)
      (𝓝 (fderivWithin ℝ Φ (Set.Ici 0) x (z - x))) := by
  have hF : HasFDerivWithinAt Φ (fderivWithin ℝ Φ (Ici 0) x) (Ici 0) x :=
    (hd x hx).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun t : ℝ => x + t • (z - x)) (z - x) (Icc 0 1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const (z - x)).const_add x
    simpa using this.hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => x + t • (z - x)) (Icc 0 1) (Ici 0) :=
    fun t ht => line_mem hx hz ht.1 ht.2
  have hc := hF.comp_hasDerivWithinAt_of_eq 0 hl hmaps (by simp)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hc
  have e : Icc (0:ℝ) 1 \ {0} = Ioc 0 1 := by
    ext t; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, h1⟩, hne⟩; exact ⟨lt_of_le_of_ne h0 (Ne.symm hne), h1⟩
    · rintro ⟨h0, h1⟩; exact ⟨⟨h0.le, h1⟩, h0.ne'⟩
  rw [e, nhdsWithin_Ioc_eq_nhdsGT one_pos] at hc
  refine hc.congr' (Eventually.of_forall fun t => ?_)
  simp [slope_def_field, Function.comp]

end CarbonPricingTraffic.Pot

namespace CarbonPricingTraffic.Pot2

open Filter Topology Set CarbonPricingTraffic.Pot CarbonPricingTraffic.Aux

variable {N : Inst}

lemma feas_nonneg {x : N.Flow} (hx : x ∈ N.feasible) : (0 : N.Flow) ≤ x := fun ip => hx.1 ip

lemma line_feas {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : x + t • (z - x) ∈ N.feasible := by
  have := feasible_convex N hx hz (sub_nonneg.2 ht1) ht0 (by ring)
  convert this using 1
  ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma pot_slope {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : HasPotentialOn N.feasible Φ c)
    {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) :
    Tendsto (fun t => (Φ (x + t • (z - x)) - Φ x) / t) (𝓝[>] 0)
      (𝓝 (∑ ip, c x ip * (z ip - x ip))) := by
  have := slope_tendsto Φ hΦ.1 (feas_nonneg hx) (feas_nonneg hz)
  rwa [grad_apply Φ (c x) x (hΦ.2 x hx)] at this

lemma ev_Ioc : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos

lemma pot_grad_le {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : IsConvexPotential N.feasible Φ c)
    {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) :
    ∑ ip, c x ip * (z ip - x ip) ≤ Φ z - Φ x := by
  refine le_of_tendsto (pot_slope hΦ.1 hx hz) ?_
  filter_upwards [ev_Ioc] with t ht
  rw [div_le_iff₀ ht.1]
  have hc := hΦ.2.2 (x := x) (y := z) (feas_nonneg hx) (feas_nonneg hz)
    (sub_nonneg.2 ht.2) ht.1.le (by ring)
  have e : (1 - t) • x + t • z = x + t • (z - x) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  nlinarith

lemma pot_affine {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : HasPotentialOn N.feasible Φ c)
    (haff : IsAffineOnOrthant Φ) {x z : N.Flow} (hx : x ∈ N.feasible) (hz : z ∈ N.feasible) :
    ∑ ip, c x ip * (z ip - x ip) = Φ z - Φ x := by
  obtain ⟨a, b, hab⟩ := haff
  refine tendsto_nhds_unique (pot_slope hΦ hx hz) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ev_Ioc] with t ht
  have hl : x + t • (z - x) ∈ Ici (0 : N.Flow) :=
    feas_nonneg (line_feas hx hz ht.1.le ht.2)
  rw [hab _ hl, hab _ (feas_nonneg hx), hab _ (feas_nonneg hz)]
  have e : ∑ k, a k * (x + t • (z - x)) k = ∑ k, a k * x k + t * (∑ k, a k * z k - ∑ k, a k * x k) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, eq_div_iff ht.1.ne']; ring

lemma pot_contOn {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : HasPotentialOn N.feasible Φ c) :
    ContinuousOn Φ N.feasible :=
  hΦ.1.continuousOn.mono fun x hx => feas_nonneg hx

end CarbonPricingTraffic.Pot2
namespace CarbonPricingTraffic.Aux3

lemma lin_comb {κ : Type} [Fintype κ] (c u v : κ → ℝ) (a b : ℝ) :
    ∑ k, c k * (a * u k + b * v k) = a * ∑ k, c k * u k + b * ∑ k, c k * v k := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

lemma sum_update_mul {κ : Type} [Fintype κ] [DecidableEq κ] (f a : κ → ℝ) (j : κ) (v : ℝ) :
    ∑ k, Function.update f j v k * a k = ∑ k, f k * a k + (v - f j) * a j := by
  have : ∀ k, Function.update f j v k * a k = f k * a k + (if k = j then (v - f j) * a j else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk; simp; ring
    · simp [hk]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pricedCost_pair {N : Inst} {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (price : J → ℝ) (x z : N.Flow) :
    ∑ ip, Inst.pricedCost τ g price x ip * z ip =
      ∑ ip, τ x ip * z ip + ∑ j, price j * ∑ ip, g j x ip * z ip := by
  simp only [Inst.pricedCost, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring

end CarbonPricingTraffic.Aux3
namespace CarbonPricingTraffic.Aux4

open Inst

lemma wardrop_vi {N : Inst} (c x : N.Flow) (hx : x ∈ N.feasible)
    (hw : ∀ (i : N.I) (p q : N.P i), 0 < x ⟨i, p⟩ → c ⟨i, p⟩ ≤ c ⟨i, q⟩)
    (z : N.Flow) (hz : z ∈ N.feasible) : ∑ ip, c ip * x ip ≤ ∑ ip, c ip * z ip := by
  let μ : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩)
  have hμle : ∀ ip : N.Path, μ ip.1 ≤ c ip := fun ip =>
    Finset.inf'_le (fun p : N.P ip.1 => c ⟨ip.1, p⟩) (Finset.mem_univ ip.2)
  have hμeq : ∀ ip : N.Path, c ip * x ip = μ ip.1 * x ip := by
    intro ⟨i, p⟩
    rcases (hx.1 ⟨i, p⟩).lt_or_eq with h | h
    · have h1 : c ⟨i, p⟩ ≤ μ i := Finset.le_inf' _ _ (fun q _ => hw i p q h)
      rw [le_antisymm h1 (hμle ⟨i, p⟩)]
    · rw [← h]; simp
  have hsum : ∀ w : N.Flow, w ∈ N.feasible → ∑ ip, μ ip.1 * w ip = ∑ i, μ i * N.d i := by
    intro w hw
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw.2 i, Finset.mul_sum]
  calc ∑ ip, c ip * x ip = ∑ ip, μ ip.1 * x ip := Finset.sum_congr rfl fun ip _ => hμeq ip
    _ = ∑ ip, μ ip.1 * z ip := by rw [hsum x hx, hsum z hz]
    _ ≤ ∑ ip, c ip * z ip :=
      Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_right (hμle ip) (hz.1 ip)

lemma sum_sub_mul {κ : Type} [Fintype κ] (c u v : κ → ℝ) :
    ∑ k, c k * (u k - v k) = ∑ k, c k * u k - ∑ k, c k * v k := by
  simp only [mul_sub, Finset.sum_sub_distrib]

end CarbonPricingTraffic.Aux4

namespace CarbonPricingTraffic.WEM

open Filter Topology CarbonPricingTraffic.Aux CarbonPricingTraffic.Aux2 CarbonPricingTraffic.Aux3
  CarbonPricingTraffic.Aux4 CarbonPricingTraffic.Pot2

variable {N : Inst}

/-- Proposition 4.1 for several classes: `WE(λ)` is the set of minimizers of `Φ + ∑ λ_j Ψ_j`. -/
lemma we_iff_min_multi {J : Type} [Fintype J] {τ : N.Flow → N.Flow} {g : J → N.Flow → N.Flow}
    {Φ : N.Flow → ℝ} {Ψ : J → N.Flow → ℝ} (hΦ : IsConvexPotential N.feasible Φ τ)
    (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j)) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (x : N.Flow) :
    x ∈ N.WE τ g lam ↔ x ∈ N.feasible ∧ ∀ z ∈ N.feasible,
      Φ x + ∑ j, lam j * Ψ j x ≤ Φ z + ∑ j, lam j * Ψ j z := by
  constructor
  · intro hx
    refine ⟨hx.1, fun z hz => ?_⟩
    have hv := wardrop_vi _ x hx.1 hx.2 z hz
    rw [pricedCost_pair, pricedCost_pair] at hv
    have hg := pot_grad_le hΦ hx.1 hz
    rw [sum_sub_mul] at hg
    have hgj : ∑ j, lam j * (∑ ip, g j x ip * z ip - ∑ ip, g j x ip * x ip) ≤
        ∑ j, lam j * (Ψ j z - Ψ j x) := Finset.sum_le_sum fun j _ => by
      have := pot_grad_le (hΨ j) hx.1 hz
      rw [sum_sub_mul] at this
      exact mul_le_mul_of_nonneg_left this (hlam j)
    simp only [mul_sub, Finset.sum_sub_distrib] at hgj
    linarith
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun i p q hp => vi_wardrop N _ x hx (fun z hz => ?_) i p q hp⟩
    have hlim : Tendsto (fun s => (Φ (x + s • (z - x)) - Φ x) / s +
        ∑ j, lam j * ((Ψ j (x + s • (z - x)) - Ψ j x) / s)) (𝓝[>] 0)
        (𝓝 (∑ ip, τ x ip * (z ip - x ip) + ∑ j, lam j * ∑ ip, g j x ip * (z ip - x ip))) :=
      (pot_slope hΦ.1 hx hz).add (tendsto_finsetSum _ fun j _ =>
        tendsto_const_nhds.mul (pot_slope (hΨ j).1 hx hz))
    have hge : 0 ≤ ∑ ip, τ x ip * (z ip - x ip) + ∑ j, lam j * ∑ ip, g j x ip * (z ip - x ip) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [ev_Ioc] with s hs
      have hm := hmin _ (line_feas hx hz hs.1.le hs.2)
      have hs0 : s ≠ 0 := hs.1.ne'
      have e : ((Φ (x + s • (z - x)) - Φ x) / s +
          ∑ j, lam j * ((Ψ j (x + s • (z - x)) - Ψ j x) / s)) * s =
          (Φ (x + s • (z - x)) + ∑ j, lam j * Ψ j (x + s • (z - x))) -
            (Φ x + ∑ j, lam j * Ψ j x) := by
        rw [add_mul, Finset.sum_mul]
        have : ∀ j, lam j * ((Ψ j (x + s • (z - x)) - Ψ j x) / s) * s =
            lam j * Ψ j (x + s • (z - x)) - lam j * Ψ j x := fun j => by
          rw [mul_assoc, div_mul_cancel₀ _ hs0]; ring
        simp only [this, Finset.sum_sub_distrib]
        rw [div_mul_cancel₀ _ hs0]; ring
      have h0 : 0 * s ≤ ((Φ (x + s • (z - x)) - Φ x) / s +
          ∑ j, lam j * ((Ψ j (x + s • (z - x)) - Ψ j x) / s)) * s := by
        rw [e, zero_mul]; linarith
      exact le_of_mul_le_mul_right h0 hs.1
    have hpc := pricedCost_pair τ g lam x (z - x)
    simp only [Pi.sub_apply] at hpc
    rw [← hpc] at hge
    simp only [mul_sub, Finset.sum_sub_distrib] at hge
    linarith

end CarbonPricingTraffic.WEM

namespace CarbonPricingTraffic.Cor41

open Classical

/-- A linear function `x ↦ ⟨a, x⟩` is a convex potential of the constant field `a`. -/
lemma linear_potential {N : Inst} (a : N.Flow) :
    IsConvexPotential N.feasible (fun x => ∑ ip, a ip * x ip) (fun _ => a) := by
  let L : N.Flow →L[ℝ] ℝ := ∑ ip, a ip • (ContinuousLinearMap.proj ip : N.Flow →L[ℝ] ℝ)
  have hL : ∀ x, L x = ∑ ip, a ip * x ip := by
    intro x; simp [L]
  have hLf : (fun x : N.Flow => ∑ ip, a ip * x ip) = L := funext fun x => (hL x).symm
  have hint : (interior (Set.Ici (0 : N.Flow))).Nonempty := by
    refine ⟨fun _ => 1, mem_interior.2 ⟨Set.pi Set.univ fun _ => Set.Ioi 0, ?_, ?_, ?_⟩⟩
    · intro y hy ip; exact le_of_lt (hy ip (Set.mem_univ _))
    · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
    · intro ip _; simp
  have huniq : UniqueDiffOn ℝ (Set.Ici (0 : N.Flow)) := uniqueDiffOn_convex (convex_Ici 0) hint
  refine ⟨⟨?_, fun x hx k => ?_⟩, ?_⟩
  · rw [hLf]; exact L.differentiable.differentiableOn
  · rw [hLf, (L.hasFDerivAt.hasFDerivWithinAt).fderivWithin (huniq x (fun ip => hx.1 ip)), hL]
    simp [Pi.single_apply]
  · rw [hLf]; exact L.convexOn (convex_Ici 0)

end CarbonPricingTraffic.Cor41

open CarbonPricingTraffic CarbonPricingTraffic.Inst CarbonPricingTraffic.Aux CarbonPricingTraffic.WEM CarbonPricingTraffic.Cor41 in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y) :
    (∀ x : N.Flow, (∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ x ∈ N.WE τ (Inst.constExt g0) price ∧
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0) ↔
      N.IsOptimalP Φ (fun j y => Inst.totalExt (Inst.constExt g0) j y) B x) ∧
    ∀ price : J → ℝ, (∀ j, 0 ≤ price j) →
      ((∃ x ∈ N.WE τ (Inst.constExt g0) price, N.Respects (Inst.constExt g0) B x ∧
          ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0) ↔
        ∀ μ : J → ℝ, (∀ j, 0 ≤ μ j) →
          sInf ((fun z => Φ z + ∑ j, μ j * Inst.totalExt (Inst.constExt g0) j z) '' N.feasible) -
              ∑ j, μ j * B j ≤
            sInf ((fun z => Φ z + ∑ j, price j * Inst.totalExt (Inst.constExt g0) j z) ''
              N.feasible) - ∑ j, price j * B j) := by
  refine ⟨fun x => ?_, fun price hp => ?_⟩
  · classical
    set G : J → N.Flow → ℝ := fun j w => Inst.totalExt (Inst.constExt g0) j w with hGdef
    have hpot : ∀ j, IsConvexPotential N.feasible (G j) (Inst.constExt g0 j) :=
      fun j => linear_potential (g0 j)
    have hWE : ∀ (l : J → ℝ), (∀ j, 0 ≤ l j) → ∀ x, x ∈ N.WE τ (Inst.constExt g0) l ↔
        x ∈ N.feasible ∧ ∀ z ∈ N.feasible, Φ x + ∑ j, l j * G j x ≤ Φ z + ∑ j, l j * G j z :=
      fun l hl x => we_iff_min_multi hΦ hpot l hl x
    -- a market equilibrium flow solves (P)
    have fwd : ∀ (l : J → ℝ) (w : N.Flow), (∀ j, 0 ≤ l j) → w ∈ N.WE τ (Inst.constExt g0) l →
        (∀ j, G j w ≤ B j) → (∀ j, l j * (G j w - B j) = 0) →
        N.IsOptimalP Φ (fun j y => Inst.totalExt (Inst.constExt g0) j y) B w := by
      intro l w hl hw hr hs
      obtain ⟨hwF, hm⟩ := (hWE l hl w).1 hw
      refine ⟨⟨hwF, hr⟩, fun z ⟨hzF, hzB⟩ => ?_⟩
      have h1 := hm z hzF
      have e : ∑ j, l j * G j w = ∑ j, l j * B j :=
        Finset.sum_congr rfl fun j _ => by have := hs j; linear_combination this
      have le : ∑ j, l j * G j z ≤ ∑ j, l j * B j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hzB j) (hl j)
      linarith
    constructor
    · rintro ⟨l, hl, hw, hr, hs⟩
      exact fwd l x hl hw hr hs
    · rintro ⟨⟨hxF, hxB⟩, hopt⟩
      obtain ⟨l, hl, x₀, hx₀, hr₀, hs₀⟩ := section_5_3_market_equilibrium_feasible N τ hτ g0 B hB
      have hopt₀ := fwd l x₀ hl hx₀ hr₀ hs₀
      have hΦeq : Φ x = Φ x₀ := le_antisymm (hopt x₀ hopt₀.1) (hopt₀.2 x ⟨hxF, hxB⟩)
      obtain ⟨-, hm₀⟩ := (hWE l hl x₀).1 hx₀
      have e₀ : ∑ j, l j * G j x₀ = ∑ j, l j * B j :=
        Finset.sum_congr rfl fun j _ => by have := hs₀ j; linear_combination this
      have hm := hm₀ x hxF
      have hsum : ∑ j, l j * (G j x - B j) = 0 := by
        have : ∑ j, l j * (G j x - B j) = ∑ j, l j * G j x - ∑ j, l j * B j := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        have le : ∑ j, l j * G j x ≤ ∑ j, l j * B j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxB j) (hl j)
        rw [this]; linarith
      have hnp : ∀ j ∈ Finset.univ, l j * (G j x - B j) ≤ 0 := fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hl j) (sub_nonpos.2 (hxB j))
      have hz := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hsum
      have hs : ∀ j, l j * (G j x - B j) = 0 := fun j => hz j (Finset.mem_univ j)
      have e : ∑ j, l j * G j x = ∑ j, l j * B j :=
        Finset.sum_congr rfl fun j _ => by have := hs j; linear_combination this
      refine ⟨l, hl, (hWE l hl x).2 ⟨hxF, fun z hz => ?_⟩, hxB, hs⟩
      have := hm₀ z hz
      linarith
  · classical
    set G : J → N.Flow → ℝ := fun j w => Inst.totalExt (Inst.constExt g0) j w with hGdef
    have hpot : ∀ j, IsConvexPotential N.feasible (G j) (Inst.constExt g0 j) :=
      fun j => linear_potential (g0 j)
    have hWE : ∀ (l : J → ℝ), (∀ j, 0 ≤ l j) → ∀ x, x ∈ N.WE τ (Inst.constExt g0) l ↔
        x ∈ N.feasible ∧ ∀ z ∈ N.feasible, Φ x + ∑ j, l j * G j x ≤ Φ z + ∑ j, l j * G j z :=
      fun l hl x => we_iff_min_multi hΦ hpot l hl x
    have hFsub : N.feasible ⊆ Set.Ici 0 := fun x hx => fun ip => hx.1 ip
    have hΦc : ContinuousOn Φ N.feasible := hΦ.1.1.continuousOn.mono hFsub
    have hGc : ∀ j, Continuous (G j) := fun j => by
      simp only [hGdef, Inst.totalExt, Inst.constExt]
      exact continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)
    have hbdd : ∀ l : J → ℝ, BddBelow ((fun z => Φ z + ∑ j, l j * G j z) '' N.feasible) := fun l =>
      (feasible_compact N).bddBelow_image (hΦc.add (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hGc j)).continuousOn)
    have hne : ∀ l : J → ℝ, ((fun z => Φ z + ∑ j, l j * G j z) '' N.feasible).Nonempty :=
      fun l => (feasible_nonempty N).image _
    have hsB : ∀ (l : J → ℝ) (w : N.Flow), (∀ j, l j * (G j w - B j) = 0) →
        ∑ j, l j * G j w = ∑ j, l j * B j := fun l w hs =>
      Finset.sum_congr rfl fun j _ => by have := hs j; linear_combination this
    -- the value of the dual function at a market equilibrium price is `Φ(x)`
    have hval : ∀ (l : J → ℝ) (w : N.Flow), (∀ j, 0 ≤ l j) → w ∈ N.WE τ (Inst.constExt g0) l →
        sInf ((fun z => Φ z + ∑ j, l j * G j z) '' N.feasible) = Φ w + ∑ j, l j * G j w := by
      intro l w hl hw
      obtain ⟨hwF, hm⟩ := (hWE l hl w).1 hw
      exact le_antisymm (csInf_le (hbdd l) ⟨w, hwF, rfl⟩)
        (le_csInf (hne l) (by rintro _ ⟨z, hz, rfl⟩; exact hm z hz))
    -- weak duality
    have hweak : ∀ (μ : J → ℝ) (w : N.Flow), (∀ j, 0 ≤ μ j) → w ∈ N.feasible → (∀ j, G j w ≤ B j) →
        sInf ((fun z => Φ z + ∑ j, μ j * G j z) '' N.feasible) - ∑ j, μ j * B j ≤ Φ w := by
      intro μ w hμ hwF hwB
      have h1 := csInf_le (hbdd μ) ⟨w, hwF, rfl⟩
      have h2 : ∑ j, μ j * G j w ≤ ∑ j, μ j * B j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwB j) (hμ j)
      simp only at h1
      linarith
    constructor
    · rintro ⟨x, hx, hr, hs⟩ μ hμ
      rw [show (fun z => Φ z + ∑ j, price j * Inst.totalExt (Inst.constExt g0) j z) =
        (fun z => Φ z + ∑ j, price j * G j z) from rfl, hval price x hp hx, hsB price x hs]
      have := hweak μ x hμ hx.1 hr
      linarith
    · intro hmax
      obtain ⟨l, hl, x₀, hx₀, hr₀, hs₀⟩ := section_5_3_market_equilibrium_feasible N τ hτ g0 B hB
      have hq0 := hmax l hl
      change sInf ((fun z => Φ z + ∑ j, l j * G j z) '' N.feasible) - ∑ j, l j * B j ≤
        sInf ((fun z => Φ z + ∑ j, price j * G j z) '' N.feasible) - ∑ j, price j * B j at hq0
      rw [hval l x₀ hl hx₀, hsB l x₀ hs₀] at hq0
      have hle := csInf_le (hbdd price) ⟨x₀, hx₀.1, rfl⟩
      simp only at hle
      have h2 : ∑ j, price j * G j x₀ ≤ ∑ j, price j * B j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr₀ j) (hp j)
      have hsum : ∑ j, price j * (G j x₀ - B j) = 0 := by
        have : ∑ j, price j * (G j x₀ - B j) = ∑ j, price j * G j x₀ - ∑ j, price j * B j := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]; linarith
      have hnp : ∀ j ∈ Finset.univ, price j * (G j x₀ - B j) ≤ 0 := fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hp j) (sub_nonpos.2 (hr₀ j))
      have hz := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hsum
      have hs : ∀ j, price j * (G j x₀ - B j) = 0 := fun j => hz j (Finset.mem_univ j)
      refine ⟨x₀, (hWE price hp x₀).2 ⟨hx₀.1, fun z hz => ?_⟩, hr₀, hs⟩
      have := csInf_le (hbdd price) ⟨z, hz, rfl⟩
      simp only at this
      have e := hsB price x₀ hs
      linarith
