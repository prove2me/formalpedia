-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_2_explicit_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:23:07.360845+00:00
-- url     : https://prove2.me/submissions/5a1a78ed-be4b-4c11-84fd-7aee4d7a89f4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_6e.hex_d1.Thm_CarbonPricingTraffic_theorem_4_2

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

namespace CarbonPricingTraffic.Euler

open Filter Topology Set CarbonPricingTraffic.Aux CarbonPricingTraffic.Pot CarbonPricingTraffic.Pot2

variable {N : Inst}

/-- Euler's identity for positively homogeneous potentials: `⟨g(x), x⟩ = κ Ψ(x)` on `F`. -/
lemma euler {Ψ : N.Flow → ℝ} {g : N.Flow → N.Flow} (hΨ : HasPotentialOn N.feasible Ψ g) (κ : ℝ)
    (hhom : PosHomogeneous Ψ κ) {x : N.Flow} (hx : x ∈ N.feasible) :
    ∑ ip, g x ip * x ip = κ * Ψ x := by
  have hF : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ (Ici 0) x) (Ici 0) x :=
    (hΨ.1 x (feas_nonneg hx)).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun a : ℝ => a • x) x (Ioi 0) 1 := by
    have := ((hasDerivAt_id (1 : ℝ)).smul_const x).hasDerivWithinAt (s := Ioi 0)
    simpa using this
  have hmaps : MapsTo (fun a : ℝ => a • x) (Ioi 0) (Ici 0) := fun a ha =>
    smul_nonneg (le_of_lt ha) (feas_nonneg hx)
  have h1 : HasDerivAt (Ψ ∘ fun a : ℝ => a • x) (fderivWithin ℝ Ψ (Ici 0) x x) 1 :=
    (hF.comp_hasDerivWithinAt_of_eq 1 hl hmaps (by simp)).hasDerivAt (Ioi_mem_nhds one_pos)
  have h2 : HasDerivAt (fun a : ℝ => a ^ κ * Ψ x) (κ * 1 ^ (κ - 1) * Ψ x) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).mul_const (Ψ x)
  have heq : (Ψ ∘ fun a : ℝ => a • x) =ᶠ[𝓝 1] fun a => a ^ κ * Ψ x := by
    filter_upwards [Ioi_mem_nhds one_pos] with a ha
    simp only [Function.comp, hhom a ha x (feas_nonneg hx), smul_eq_mul]
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [grad_apply Ψ (g x) x (hΨ.2 x hx)] at this
  rw [this]; simp

/-- A potential homogeneous of degree `0` is constant on `ℝ^P_{≥0}`. -/
lemma hom0_const {Ψ : N.Flow → ℝ} {g : N.Flow → N.Flow} (hΨ : HasPotentialOn N.feasible Ψ g)
    (hhom : PosHomogeneous Ψ 0) {x : N.Flow} (hx : 0 ≤ x) : Ψ x = Ψ 0 := by
  have hc : ContinuousWithinAt Ψ (Ici 0) 0 := (hΨ.1 0 (le_refl (0 : N.Flow))).continuousWithinAt
  have ht : Tendsto (fun a : ℝ => a • x) (𝓝[>] 0) (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun a : ℝ => a • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact smul_nonneg (le_of_lt ha) hx
  have hlim := hc.tendsto.comp ht
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [self_mem_nhdsWithin] with a ha
  simp [Function.comp, hhom a ha x hx]

/-- A continuous potential homogeneous of positive degree vanishes at `0`. -/
lemma hom_zero {Ψ : N.Flow → ℝ} {g : N.Flow → N.Flow} (hΨ : HasPotentialOn N.feasible Ψ g)
    {κ : ℝ} (hκ : 0 < κ) (hhom : PosHomogeneous Ψ κ) : Ψ 0 = 0 := by
  have h := hhom 2 two_pos 0 (le_refl (0 : N.Flow))
  simp only [smul_zero, smul_eq_mul] at h
  have h2 : (1 : ℝ) < 2 ^ κ := Real.one_lt_rpow (by norm_num) hκ
  nlinarith [h]

end CarbonPricingTraffic.Euler

namespace CarbonPricingTraffic.C42

open Filter Topology Set CarbonPricingTraffic.Aux CarbonPricingTraffic.Pot2 CarbonPricingTraffic.Euler

variable {N : Inst}

lemma split_sum (c x y : N.Flow) :
    ∑ ip, c ip * y ip = ∑ ip, c ip * (y ip - x ip) + ∑ ip, c ip * x ip := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- A potential homogeneous of degree `κ ∈ (0,1)` vanishes on `F`. -/
lemma hom_small_zero {Ψ : N.Flow → ℝ} {g : N.Flow → N.Flow} (hΨ : IsConvexPotential N.feasible Ψ g)
    (hg : ∀ x ∈ N.feasible, ∀ ip, 0 ≤ g x ip) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hhom : PosHomogeneous Ψ κ) {z : N.Flow} (hz : z ∈ N.feasible) : Ψ z = 0 := by
  have hz0 := feas_nonneg hz
  have hge : 0 ≤ Ψ z := by
    have he := euler hΨ.1 κ hhom hz
    have : 0 ≤ ∑ ip, g z ip * z ip := Finset.sum_nonneg fun ip _ => mul_nonneg (hg z hz ip) (hz.1 ip)
    nlinarith
  have hc := hΨ.2.2 (x := z) (y := (0 : N.Flow)) hz0 (le_refl (0 : N.Flow)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_zero, add_zero, smul_eq_mul] at hc
  rw [hom_zero hΨ.1 hκ0 hhom, hhom (1 / 2) (by norm_num) z hz0, smul_eq_mul] at hc
  have hlt : (1 / 2 : ℝ) ^ (1 : ℝ) < (1 / 2) ^ κ :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hκ1
  rw [Real.rpow_one] at hlt
  nlinarith

/-- Homogeneous convex potentials give `(α, β)`-smoothness with `α / (1 - β) = 1`. -/
lemma smooth_hom {Ψ : N.Flow → ℝ} {g : N.Flow → N.Flow} (hΨ : IsConvexPotential N.feasible Ψ g)
    (hg : ∀ x ∈ N.feasible, ∀ ip, 0 ≤ g x ip) (κ : ℝ) (hκ : 0 ≤ κ) (hhom : PosHomogeneous Ψ κ) :
    IsSmooth N g (if 1 ≤ κ then 1 / κ else 1) (if 1 ≤ κ then 1 - 1 / κ else 0) ∧
      (if 1 ≤ κ then 1 / κ else 1) / (1 - (if 1 ≤ κ then 1 - 1 / κ else 0)) = 1 := by
  by_cases h1 : 1 ≤ κ
  · simp only [if_pos h1]
    have hκp : 0 < κ := by linarith
    have hinv : 1 / κ ≤ 1 := by rw [div_le_one hκp]; exact h1
    refine ⟨⟨by positivity, by linarith, by have : 0 < 1 / κ := by positivity
                                            linarith, hg, fun x hx y hy => ?_⟩, ?_⟩
    · have hgr := pot_grad_le hΨ hx hy
      have ex := euler hΨ.1 κ hhom hx
      have ey := euler hΨ.1 κ hhom hy
      rw [split_sum (g x) x y, ex, ey]
      have e1 : 1 / κ * (κ * Ψ y) = Ψ y := by field_simp
      have e2 : (1 - 1 / κ) * (κ * Ψ x) = κ * Ψ x - Ψ x := by field_simp
      linarith
    · rw [sub_sub_cancel, div_self (by positivity)]
  · simp only [if_neg h1]
    refine ⟨⟨one_pos, le_refl _, zero_lt_one, hg, fun x hx y hy => ?_⟩, by norm_num⟩
    have hyy : 0 ≤ ∑ ip, g y ip * y ip :=
      Finset.sum_nonneg fun ip _ => mul_nonneg (hg y hy ip) (hy.1 ip)
    have hgr := pot_grad_le hΨ hx hy
    have ex := euler hΨ.1 κ hhom hx
    rw [split_sum (g x) x y, ex]
    rcases hκ.lt_or_eq with hκp | hκ0
    · rw [hom_small_zero hΨ hg hκp (by linarith) hhom hx,
        hom_small_zero hΨ hg hκp (by linarith) hhom hy] at hgr
      rw [hom_small_zero hΨ hg hκp (by linarith) hhom hx]
      linarith
    · subst hκ0
      rw [hom0_const hΨ.1 hhom (feas_nonneg hx), hom0_const hΨ.1 hhom (feas_nonneg hy)] at hgr
      linarith

end CarbonPricingTraffic.C42

open CarbonPricingTraffic CarbonPricingTraffic.Aux CarbonPricingTraffic.Pot2 CarbonPricingTraffic.Euler
  CarbonPricingTraffic.C42 in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ∀ x ∈ N.feasible, ∀ ip, 0 ≤ g j x ip)
    (Ψ : J → N.Flow → ℝ) (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j)
    (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j)) (hhom : ∀ j, PosHomogeneous (Ψ j) (κ j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) (ρ : ℝ) (hρ : ∑ j, Inst.totalExt g j y / B j < ρ) :
    N.StrictlyImplementable τ g (fun j => ρ * B j) := by
  have hsm := fun j => smooth_hom (hΨ j) (hg j) (κ j) (hκ j) (hhom j)
  have hG0 : ∀ j, 0 ≤ Inst.totalExt g j y := fun j =>
    Finset.sum_nonneg fun ip _ => mul_nonneg (hg j y hy ip) (hy.1 ip)
  have hBpos : ∀ j, 0 < B j := fun j => lt_of_le_of_lt (hG0 j) (hyB j)
  have hU : 0 ≤ ∑ j, Inst.totalExt g j y / B j :=
    Finset.sum_nonneg fun j _ => div_nonneg (hG0 j) (hBpos j).le
  have h := theorem_4_2 N τ g Φ Ψ hΦ hΨ _ _ (fun j => (hsm j).1) B hB y hy hyB ρ hρ
  obtain ⟨h1, h2, h3, -⟩ := h
  have e : (fun j => ρ * ((if 1 ≤ κ j then 1 / κ j else 1) /
      (1 - (if 1 ≤ κ j then 1 - 1 / κ j else 0))) * B j) = fun j => ρ * B j := by
    funext j; rw [(hsm j).2, mul_one]
  rw [e] at h3
  refine ⟨fun j => mul_nonneg (by linarith) (hB j), _, h1, ?_, h3⟩
  obtain ⟨x, hx⟩ := h2
  exact ⟨x, hx, h3 x hx⟩
