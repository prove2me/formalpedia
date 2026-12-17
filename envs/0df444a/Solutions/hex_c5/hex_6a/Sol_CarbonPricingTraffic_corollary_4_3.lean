-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:58:06.138587+00:00
-- url     : https://prove2.me/submissions/414640bf-d808-41eb-ab6c-b523720b1a43

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_98.hex_2f.Thm_Kakutani1941_FixedPoint_kakutani_fixed_point
import Theorems.hex_71.hex_0e.Thm_CarbonPricingTraffic_theorem_4_1

namespace KakPi

/-- Kakutani's fixed point theorem on a finite product `ι → ℝ`, with a sequentially closed graph. -/
theorem kakutani_pi {ι : Type} [Fintype ι] (S : Set (ι → ℝ)) (hS : IsCompact S)
    (hSc : Convex ℝ S) (hSne : S.Nonempty) (Φ : (ι → ℝ) → Set (ι → ℝ))
    (hΦS : ∀ x ∈ S, Φ x ⊆ S) (hΦne : ∀ x ∈ S, (Φ x).Nonempty)
    (hΦconv : ∀ x ∈ S, Convex ℝ (Φ x))
    (hgraph : ∀ (x y : ℕ → ι → ℝ) (x₀ y₀ : ι → ℝ), (∀ n, x n ∈ S) → x₀ ∈ S →
      Filter.Tendsto x Filter.atTop (nhds x₀) → (∀ n, y n ∈ Φ (x n)) →
      Filter.Tendsto y Filter.atTop (nhds y₀) → y₀ ∈ Φ x₀) :
    ∃ x ∈ S, x ∈ Φ x := by
  have hrank : Module.finrank ℝ (ι → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (Fintype.card ι))) := by simp
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    ContinuousLinearEquiv.ofFinrankEq hrank
  let S' := e '' S
  let Φ' : EuclideanSpace ℝ (Fin (Fintype.card ι)) → Set (EuclideanSpace ℝ (Fin (Fintype.card ι))) :=
    fun y => e '' Φ (e.symm y)
  have hS'c : IsCompact S' := hS.image e.continuous
  have hmem : ∀ y ∈ S', e.symm y ∈ S := by
    rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have H1 : ∀ x ∈ S', Kakutani1941.FixedPoint.IsClosedConvexSubset S' (Φ' x) := by
    intro y hy
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hΦS _ (hmem y hy) hz, rfl⟩
    · -- closed: the image of a sequentially closed set
      have hcl : IsClosed (Φ (e.symm y)) := by
        refine isClosed_of_closure_subset fun z hz => ?_
        obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.1 hz
        exact hgraph (fun _ => e.symm y) w (e.symm y) z (fun _ => hmem y hy) (hmem y hy)
          tendsto_const_nhds hw hwt
      have : Φ' y = e.symm ⁻¹' Φ (e.symm y) := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro hz; exact ⟨e.symm z, hz, by simp⟩
      rw [this]; exact hcl.preimage e.symm.continuous
    · exact (hΦconv _ (hmem y hy)).linear_image e.toLinearEquiv.toLinearMap
  have H2 : ∀ x ∈ S', (Φ' x).Nonempty := by
    intro y hy; exact (hΦne _ (hmem y hy)).image _
  have H3 : Kakutani1941.FixedPoint.IsUpperSemicontinuous S' Φ' := by
    intro x y x₀ y₀ hx hx₀ hxt hy hyt
    have h := hgraph (fun n => e.symm (x n)) (fun n => e.symm (y n)) (e.symm x₀) (e.symm y₀)
      (fun n => hmem _ (hx n)) (hmem _ hx₀) ((e.symm.continuous.tendsto _).comp hxt) ?_
      ((e.symm.continuous.tendsto _).comp hyt)
    · exact ⟨e.symm y₀, h, by simp⟩
    · intro n
      obtain ⟨w, hw, hwy⟩ := hy n
      have : w = e.symm (y n) := by rw [← hwy]; simp
      rw [← this]; exact hw

  obtain ⟨y, hyS, hyΦ⟩ := Kakutani1941.FixedPoint.kakutani_fixed_point (S := S')
    hS'c.isBounded hS'c.isClosed (hSc.linear_image e.toLinearEquiv.toLinearMap)
    (hSne.image _) Φ' H1 H2 H3
  refine ⟨e.symm y, hmem y hyS, ?_⟩
  obtain ⟨z, hz, hzy⟩ := hyΦ
  have : z = e.symm y := by rw [← hzy]; simp
  rw [this] at hz; exact hz

end KakPi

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

namespace CarbonPricingTraffic.T34P

open Filter Topology CarbonPricingTraffic.Aux CarbonPricingTraffic.Aux2 CarbonPricingTraffic.Aux3
  CarbonPricingTraffic.Pot2

lemma tendsto_onR {N : Inst} {f : N.Flow → ℝ} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

/-- Theorem 3.4 with the continuity of `g` replaced by convex potentials `Ψ_j` of `g_j` and
continuity of the totals `G_j` on `F`: the best response of the flow player minimizes the convex
function `z ↦ ⟨τ(x), z⟩ + ∑_j λ_j Ψ_j(z)` over `F`. -/
theorem impl_pot (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (Ψ : J → N.Flow → ℝ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (hGc : ∀ j, ContinuousOn (Inst.totalExt g j) N.feasible) (α β : J → ℝ)
    (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j))
    (B : J → ℝ) (y : N.Flow) (hB0 : ∀ j, 0 ≤ B j) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧
      ∃ x ∈ N.WE τ g price, N.Respects g (fun j => α j / (1 - β j) * B j) x := by
  classical
  set D := maxGap N τ y with hDdef
  have hgap_cont : ContinuousOn (fun x => ∑ ip, τ x ip * (y ip - x ip)) N.feasible :=
    continuousOn_finsetSum _ fun ip _ =>
      ((continuous_apply ip).comp_continuousOn hτ).mul
        (continuousOn_const.sub (continuous_apply ip).continuousOn)
  have hD : ∀ x ∈ N.feasible, ∑ ip, τ x ip * (y ip - x ip) ≤ D := fun x hx =>
    le_csSup ((feasible_compact N).image_of_continuousOn hgap_cont).bddAbove ⟨x, hx, rfl⟩
  set B' : J → ℝ := fun j => α j / (1 - β j) * B j with hB'def
  set δ : J → ℝ := fun j => B j - Inst.totalExt g j y with hδdef
  have hδ : ∀ j, 0 < δ j := fun j => sub_pos.2 (hyB j)
  have hα : ∀ j, 0 < α j := fun j => (hsmooth j).1
  have hβ : ∀ j, 0 < 1 - β j := fun j => sub_pos.2 (hsmooth j).2.2.1
  set M : J → ℝ := fun j => max (D / (α j * δ j)) 0 + 1 with hMdef
  have hM : ∀ j, 0 ≤ M j := fun j => by
    have := le_max_right (D / (α j * δ j)) 0; simp only [hMdef]; linarith
  -- the product space `F × Λ` inside `ℝ^{P ⊕ J}`
  let xp : (N.Path ⊕ J → ℝ) → N.Flow := fun w ip => w (Sum.inl ip)
  let lp : (N.Path ⊕ J → ℝ) → (J → ℝ) := fun w j => w (Sum.inr j)
  have hxp : Continuous xp := continuous_pi fun ip => continuous_apply _
  have hlp : Continuous lp := continuous_pi fun j => continuous_apply _
  let S : Set (N.Path ⊕ J → ℝ) := {w | xp w ∈ N.feasible ∧ ∀ j, 0 ≤ lp w j ∧ lp w j ≤ M j}
  let cost : (N.Path ⊕ J → ℝ) → N.Flow := fun w => Inst.pricedCost τ g (lp w) (xp w)
  let ex : (N.Path ⊕ J → ℝ) → J → ℝ := fun w j => Inst.totalExt g j (xp w) - B' j
  let obj : (N.Path ⊕ J → ℝ) → N.Flow → ℝ := fun w z =>
    ∑ ip, τ (xp w) ip * z ip + ∑ j, lp w j * Ψ j z
  have hΨc : ∀ j, ContinuousOn (Ψ j) N.feasible := fun j => pot_contOn (hΨ j).1
  have hobjc : ∀ w, ContinuousOn (obj w) N.feasible := fun w =>
    (continuous_lin (τ (xp w))).continuousOn.add
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hΨc j))
  let Φ : (N.Path ⊕ J → ℝ) → Set (N.Path ⊕ J → ℝ) := fun w => {w' | w' ∈ S ∧
    (∀ z ∈ N.feasible, obj w (xp w') ≤ obj w z) ∧
    (∀ μ : J → ℝ, (∀ j, 0 ≤ μ j ∧ μ j ≤ M j) → ∑ j, μ j * ex w j ≤ ∑ j, lp w' j * ex w j)}
  have hScl : IsClosed S := by
    have h2 : IsClosed {w : N.Path ⊕ J → ℝ | ∀ j, 0 ≤ lp w j ∧ lp w j ≤ M j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => IsClosed.inter
        (isClosed_le continuous_const ((continuous_apply j).comp hlp))
        (isClosed_le ((continuous_apply j).comp hlp) continuous_const)
    exact IsClosed.inter ((feasible_closed N).preimage hxp) h2
  have hScomp : IsCompact S := by
    refine (isCompact_Icc (a := (0 : N.Path ⊕ J → ℝ))
      (b := Sum.elim (fun ip => N.d ip.1) M)).of_isClosed_subset hScl fun w hw => ⟨?_, ?_⟩
    · rintro (ip | j)
      · exact hw.1.1 ip
      · exact (hw.2 j).1
    · rintro (ip | j)
      · exact feasible_le N hw.1 ip
      · exact (hw.2 j).2
  have hSne : S.Nonempty := ⟨Sum.elim y (fun _ => 0), hy, fun j => ⟨le_refl _, hM j⟩⟩
  have hSconv : Convex ℝ S := by
    intro w1 hw1 w2 hw2 a b ha hb hab
    refine ⟨feasible_convex N hw1.1 hw2.1 ha hb hab, fun j => ⟨?_, ?_⟩⟩
    · show 0 ≤ a * w1 (Sum.inr j) + b * w2 (Sum.inr j)
      exact add_nonneg (mul_nonneg ha (hw1.2 j).1) (mul_nonneg hb (hw2.2 j).1)
    · show a * w1 (Sum.inr j) + b * w2 (Sum.inr j) ≤ M j
      have h1 := mul_le_mul_of_nonneg_left (hw1.2 j).2 ha
      have h2 := mul_le_mul_of_nonneg_left (hw2.2 j).2 hb
      have : a * M j + b * M j = M j := by rw [← add_mul, hab, one_mul]
      linarith
  have hcost_t : ∀ (w : ℕ → N.Path ⊕ J → ℝ) (w₀ : N.Path ⊕ J → ℝ), (∀ n, w n ∈ S) → w₀ ∈ S →
      Filter.Tendsto w Filter.atTop (nhds w₀) →
      Filter.Tendsto (fun n => τ (xp (w n))) Filter.atTop (nhds (τ (xp w₀))) ∧
      Filter.Tendsto (fun n => lp (w n)) Filter.atTop (nhds (lp w₀)) ∧
      ∀ j, Filter.Tendsto (fun n => ex (w n) j) Filter.atTop (nhds (ex w₀ j)) := by
    intro w w₀ hw hw₀ ht
    have hxt : Filter.Tendsto (fun n => xp (w n)) Filter.atTop (nhds (xp w₀)) :=
      (hxp.tendsto _).comp ht
    have hlt : Filter.Tendsto (fun n => lp (w n)) Filter.atTop (nhds (lp w₀)) :=
      (hlp.tendsto _).comp ht
    have hτt := tendsto_on hτ (fun n => (hw n).1) hw₀.1 hxt
    refine ⟨hτt, hlt, fun j => ?_⟩
    exact (tendsto_onR (hGc j) (fun n => (hw n).1) hw₀.1 hxt).sub tendsto_const_nhds
  obtain ⟨w, hwS, hwΦ⟩ := KakPi.kakutani_pi S hScomp hSconv hSne Φ
    (fun w _ w' hw' => hw'.1)
    (fun w hw => by
      obtain ⟨x', hx', hmin⟩ := (feasible_compact N).exists_isMinOn (feasible_nonempty N)
        (hobjc w)
      let l' : J → ℝ := fun j => if 0 ≤ ex w j then M j else 0
      refine ⟨Sum.elim x' l', ⟨hx', fun j => ?_⟩, fun z hz => hmin hz, fun μ hμ => ?_⟩
      · show 0 ≤ l' j ∧ l' j ≤ M j
        simp only [l']; split_ifs
        · exact ⟨hM j, le_refl _⟩
        · exact ⟨le_refl _, hM j⟩
      · refine Finset.sum_le_sum fun j _ => ?_
        show μ j * ex w j ≤ l' j * ex w j
        simp only [l']; split_ifs with h
        · exact mul_le_mul_of_nonneg_right (hμ j).2 h
        · push Not at h; simp only [zero_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (hμ j).1 h.le)
    (fun w hw => by
      intro w1 hw1 w2 hw2 a b ha hb hab
      refine ⟨hSconv hw1.1 hw2.1 ha hb hab, fun z hz => ?_, fun μ hμ => ?_⟩
      · have hx12 : xp (a • w1 + b • w2) = a • xp w1 + b • xp w2 := by
          funext ip; simp [xp]
        have hcv : obj w (xp (a • w1 + b • w2)) ≤ a * obj w (xp w1) + b * obj w (xp w2) := by
          rw [hx12]
          simp only [obj]
          have hl : ∑ ip, τ (xp w) ip * (a • xp w1 + b • xp w2) ip =
              a * ∑ ip, τ (xp w) ip * xp w1 ip + b * ∑ ip, τ (xp w) ip * xp w2 ip := by
            rw [← lin_comb]; rfl
          have hq : ∑ j, lp w j * Ψ j (a • xp w1 + b • xp w2) ≤
              a * ∑ j, lp w j * Ψ j (xp w1) + b * ∑ j, lp w j * Ψ j (xp w2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ => ?_
            have hc := (hΨ j).2.2 (feas_nonneg hw1.1.1) (feas_nonneg hw2.1.1) ha hb hab
            simp only [smul_eq_mul] at hc
            nlinarith [mul_le_mul_of_nonneg_left hc (hw.2 j).1]
          linarith
        have h1 := mul_le_mul_of_nonneg_left (hw1.2.1 z hz) ha
        have h2 := mul_le_mul_of_nonneg_left (hw2.2.1 z hz) hb
        have : a * obj w z + b * obj w z = obj w z := by rw [← add_mul, hab, one_mul]
        linarith
      · show _ ≤ ∑ j, (a * w1 (Sum.inr j) + b * w2 (Sum.inr j)) * ex w j
        have e : ∑ j, (a * w1 (Sum.inr j) + b * w2 (Sum.inr j)) * ex w j =
            a * ∑ j, lp w1 j * ex w j + b * ∑ j, lp w2 j * ex w j := by
          simp only [lp, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e]
        have h1 := mul_le_mul_of_nonneg_left (hw1.2.2 μ hμ) ha
        have h2 := mul_le_mul_of_nonneg_left (hw2.2.2 μ hμ) hb
        have : a * ∑ j, μ j * ex w j + b * ∑ j, μ j * ex w j = ∑ j, μ j * ex w j := by
          rw [← add_mul, hab, one_mul]
        linarith)
    (by
      intro w w' w₀ w'₀ hw hw₀ hwt hw' hw't
      obtain ⟨hτt, hlt, hext⟩ := hcost_t w w₀ hw hw₀ hwt
      have hx't : Filter.Tendsto (fun n => xp (w' n)) Filter.atTop (nhds (xp w'₀)) :=
        (hxp.tendsto _).comp hw't
      have hl't : Filter.Tendsto (fun n => lp (w' n)) Filter.atTop (nhds (lp w'₀)) :=
        (hlp.tendsto _).comp hw't
      refine ⟨hScl.mem_of_tendsto hw't (Filter.Eventually.of_forall fun n => (hw' n).1),
        fun z hz => ?_, fun μ hμ => ?_⟩
      · have hw'₀S : w'₀ ∈ S := hScl.mem_of_tendsto hw't (Filter.Eventually.of_forall fun n => (hw' n).1)
        have hΨt : ∀ j, Filter.Tendsto (fun n => Ψ j (xp (w' n))) Filter.atTop (nhds (Ψ j (xp w'₀))) :=
          fun j => tendsto_onR (hΨc j) (fun n => (hw' n).1.1) hw'₀S.1 hx't
        have hL : Filter.Tendsto (fun n => obj (w n) (xp (w' n))) Filter.atTop
            (nhds (obj w₀ (xp w'₀))) :=
          (tendsto_pair hτt hx't).add (tendsto_pair hlt (tendsto_pi_nhds.2 hΨt))
        have hR : Filter.Tendsto (fun n => obj (w n) z) Filter.atTop (nhds (obj w₀ z)) :=
          (tendsto_pair hτt tendsto_const_nhds).add (tendsto_pair hlt tendsto_const_nhds)
        exact le_of_tendsto_of_tendsto' hL hR fun n => (hw' n).2.1 z hz
      · have hext' : Filter.Tendsto (fun n => ex (w n)) Filter.atTop (nhds (ex w₀)) :=
          tendsto_pi_nhds.2 hext
        exact le_of_tendsto_of_tendsto' (tendsto_pair tendsto_const_nhds hext')
          (tendsto_pair hl't hext') fun n => (hw' n).2.2 μ hμ)
  -- the fixed point
  set xs := xp w with hxsdef
  set ls := lp w with hlsdef
  have hxsF : xs ∈ N.feasible := hwS.1
  have hls0 : ∀ j, 0 ≤ ls j := fun j => (hwS.2 j).1
  have hlsM : ∀ j, ls j ≤ M j := fun j => (hwS.2 j).2
  have hVI : ∀ z ∈ N.feasible, ∑ ip, cost w ip * xs ip ≤ ∑ ip, cost w ip * z ip := by
    intro z hz
    have hmin := hwΦ.2.1
    have hlim : Tendsto (fun s => ∑ ip, τ xs ip * (z ip - xs ip) +
        ∑ j, ls j * ((Ψ j (xs + s • (z - xs)) - Ψ j xs) / s)) (𝓝[>] 0)
        (𝓝 (∑ ip, τ xs ip * (z ip - xs ip) + ∑ j, ls j * ∑ ip, g j xs ip * (z ip - xs ip))) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ =>
        tendsto_const_nhds.mul (pot_slope (hΨ j).1 hxsF hz))
    have hge : 0 ≤ ∑ ip, τ xs ip * (z ip - xs ip) + ∑ j, ls j * ∑ ip, g j xs ip * (z ip - xs ip) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [ev_Ioc] with s hs
      have hm := hmin _ (line_feas hxsF hz hs.1.le hs.2)
      have hlin : ∑ ip, τ xs ip * (xs + s • (z - xs)) ip =
          ∑ ip, τ xs ip * xs ip + s * ∑ ip, τ xs ip * (z ip - xs ip) := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun ip _ => by ring
      have hobj : obj w (xs + s • (z - xs)) - obj w xs =
          (∑ ip, τ xs ip * (z ip - xs ip) +
            ∑ j, ls j * ((Ψ j (xs + s • (z - xs)) - Ψ j xs) / s)) * s := by
        simp only [obj]
        rw [← hxsdef, ← hlsdef, hlin, add_mul]
        have : ∀ j, ls j * ((Ψ j (xs + s • (z - xs)) - Ψ j xs) / s) * s =
            ls j * Ψ j (xs + s • (z - xs)) - ls j * Ψ j xs := fun j => by
          field_simp [hs.1.ne']
        have hsum : (∑ j, ls j * ((Ψ j (xs + s • (z - xs)) - Ψ j xs) / s)) * s =
            ∑ j, ls j * Ψ j (xs + s • (z - xs)) - ∑ j, ls j * Ψ j xs := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => this j
        rw [hsum]; ring
      have h0 : 0 * s ≤ (∑ ip, τ xs ip * (z ip - xs ip) +
            ∑ j, ls j * ((Ψ j (xs + s • (z - xs)) - Ψ j xs) / s)) * s := by
        rw [← hobj, zero_mul]; linarith
      exact le_of_mul_le_mul_right h0 hs.1
    have hpc := pricedCost_pair τ g ls xs (z - xs)
    simp only [Pi.sub_apply] at hpc
    rw [← hpc] at hge
    simp only [cost]
    rw [← hxsdef, ← hlsdef]
    simp only [mul_sub, Finset.sum_sub_distrib] at hge
    linarith
  have hmax := hwΦ.2.2
  -- complementary slackness of the price component
  have hcs1 : ∀ j, 0 ≤ ls j * ex w j := by
    intro j
    have := hmax (Function.update ls j 0) (fun k => by
      by_cases hk : k = j
      · subst hk; simp [hM k]
      · simp [hk, hls0 k, hlsM k])
    rw [sum_update_mul] at this
    linarith
  have hcs2 : ∀ j, 0 < ex w j → M j ≤ ls j := by
    intro j hj
    have := hmax (Function.update ls j (M j)) (fun k => by
      by_cases hk : k = j
      · subst hk; simp [hM k]
      · simp [hk, hls0 k, hlsM k])
    rw [sum_update_mul] at this
    by_contra h; push Not at h
    have := mul_pos (sub_pos.2 h) hj
    linarith
  -- the key inequality
  have hkey : ∀ j, ls j * (α j * δ j) ≤
      ls j * (Inst.totalExt g j xs - ∑ ip, g j xs ip * y ip) := by
    intro j
    have hsm := (hsmooth j).2.2.2.2 xs hxsF y hy
    have hB' : (1 - β j) * B' j = α j * B j := by
      simp only [hB'def]; field_simp [(hβ j).ne']
    have hexj : ex w j = Inst.totalExt g j xs - B' j := rfl
    have h1 : (1 - β j) * (ls j * ex w j) ≥ 0 := mul_nonneg (hβ j).le (hcs1 j)
    have h2 : ls j * (α j * δ j) + (1 - β j) * (ls j * ex w j) ≤
        ls j * (Inst.totalExt g j xs - ∑ ip, g j xs ip * y ip) := by
      have : α j * δ j + (1 - β j) * ex w j ≤
          Inst.totalExt g j xs - ∑ ip, g j xs ip * y ip := by
        simp only [hδdef, Inst.totalExt] at hexj hsm ⊢
        rw [hexj]
        nlinarith [hB']
      nlinarith [mul_le_mul_of_nonneg_left this (hls0 j)]
    linarith
  have hsumkey : ∑ j, ls j * (Inst.totalExt g j xs - ∑ ip, g j xs ip * y ip) ≤ D := by
    have hv := hVI y hy
    simp only [cost] at hv
    rw [pricedCost_pair, pricedCost_pair] at hv
    have hDx := hD xs hxsF
    have e1 : ∑ ip, τ xs ip * (y ip - xs ip) = ∑ ip, τ xs ip * y ip - ∑ ip, τ xs ip * xs ip := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have e2 : ∑ j, ls j * (Inst.totalExt g j xs - ∑ ip, g j xs ip * y ip) =
        ∑ j, ls j * ∑ ip, g j xs ip * xs ip - ∑ j, ls j * ∑ ip, g j xs ip * y ip := by
      simp only [Inst.totalExt, mul_sub, Finset.sum_sub_distrib]
    rw [e2]; rw [e1] at hDx
    linarith
  have hbound : ∀ j, ls j ≤ D / (α j * δ j) := by
    intro j
    rw [le_div_iff₀ (mul_pos (hα j) (hδ j))]
    calc ls j * (α j * δ j) ≤ ∑ k, ls k * (α k * δ k) :=
          Finset.single_le_sum (f := fun k => ls k * (α k * δ k))
            (fun k _ => mul_nonneg (hls0 k) (mul_pos (hα k) (hδ k)).le) (Finset.mem_univ j)
      _ ≤ ∑ k, ls k * (Inst.totalExt g k xs - ∑ ip, g k xs ip * y ip) :=
          Finset.sum_le_sum fun k _ => hkey k
      _ ≤ D := hsumkey
  refine ⟨ls, hls0, xs, ⟨hxsF, fun i p q hp => vi_wardrop N (cost w) xs hxsF hVI i p q hp⟩,
    fun j => ?_⟩
  by_contra hcon
  push Not at hcon
  have := hcs2 j (by simp only [ex]; linarith)
  have : D / (α j * δ j) < M j := by
    simp only [hMdef]; linarith [le_max_left (D / (α j * δ j)) 0]
  linarith [hbound j]

end CarbonPricingTraffic.T34P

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

namespace CarbonPricingTraffic.C43

open Filter Topology Set CarbonPricingTraffic.Aux CarbonPricingTraffic.Pot CarbonPricingTraffic.Pot2
  CarbonPricingTraffic.Euler

variable {N : Inst}

/-- Gradient inequality toward any point of the orthant. -/
lemma grad_le_orth {Φ : N.Flow → ℝ} {c : N.Flow → N.Flow} (hΦ : IsConvexPotential N.feasible Φ c)
    {x z : N.Flow} (hx : x ∈ N.feasible) (hz : 0 ≤ z) :
    ∑ ip, c x ip * (z ip - x ip) ≤ Φ z - Φ x := by
  have hs := slope_tendsto Φ hΦ.1.1 (feas_nonneg hx) hz
  rw [grad_apply Φ (c x) x (hΦ.1.2 x hx)] at hs
  have hs' : Tendsto (fun t => (Φ (x + t • (z - x)) - Φ x) / t) (𝓝[>] 0)
      (𝓝 (∑ ip, c x ip * (z ip - x ip))) := by
    simpa only [Pi.sub_apply] using hs
  refine le_of_tendsto hs' ?_
  filter_upwards [ev_Ioc] with t ht
  rw [div_le_iff₀ ht.1]
  have hc := hΦ.2.2 (x := x) (y := z) (feas_nonneg hx) hz
    (sub_nonneg.2 ht.2) ht.1.le (by ring)
  have e : (1 - t) • x + t • z = x + t • (z - x) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  nlinarith

/-- A finite sum of convex potentials is a convex potential of the sum of the fields. -/
lemma sum_pot (K : Finset ℝ) (Ψk : ℝ → N.Flow → ℝ) (gk : ℝ → N.Flow → N.Flow)
    (hpot : ∀ κ ∈ K, IsConvexPotential N.feasible (Ψk κ) (gk κ)) (g : N.Flow → N.Flow)
    (hsum : ∀ x ∈ N.feasible, g x = ∑ κ ∈ K, gk κ x) :
    IsConvexPotential N.feasible (fun x => ∑ κ ∈ K, Ψk κ x) g := by
  have hint : (interior (Set.Ici (0 : N.Flow))).Nonempty := by
    refine ⟨fun _ => 1, mem_interior.2 ⟨Set.pi Set.univ fun _ => Set.Ioi 0, ?_, ?_, ?_⟩⟩
    · intro y hy ip; exact le_of_lt (hy ip (Set.mem_univ _))
    · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
    · intro ip _; simp
  have huniq : UniqueDiffOn ℝ (Set.Ici (0 : N.Flow)) := uniqueDiffOn_convex (convex_Ici 0) hint
  have hfun : (fun x => ∑ κ ∈ K, Ψk κ x) = ∑ κ ∈ K, Ψk κ := by
    funext x; simp [Finset.sum_apply]
  refine ⟨⟨hfun ▸ DifferentiableOn.sum fun κ hκ => (hpot κ hκ).1.1, fun x hx a => ?_⟩, ?_⟩
  · rw [hfun, fderivWithin_sum (huniq x (feas_nonneg hx)) fun κ hκ => (hpot κ hκ).1.1 x (feas_nonneg hx),
      ContinuousLinearMap.sum_apply, hsum x hx, Finset.sum_apply]
    exact Finset.sum_congr rfl fun κ hκ => (hpot κ hκ).1.2 x hx a
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun κ hκ => (hpot κ hκ).2.2 hx hy ha hb hab

lemma pair_sum (K : Finset ℝ) (gk : ℝ → N.Flow → N.Flow) (g : N.Flow → N.Flow)
    (hsum : ∀ x ∈ N.feasible, g x = ∑ κ ∈ K, gk κ x) {x : N.Flow} (hx : x ∈ N.feasible)
    (y : N.Flow) : ∑ ip, g x ip * y ip = ∑ κ ∈ K, ∑ ip, gk κ x ip * y ip := by
  rw [hsum x hx, Finset.sum_comm]
  exact Finset.sum_congr rfl fun ip _ => by rw [Finset.sum_apply, Finset.sum_mul]

/-! The function `β`. -/

lemma rpow_split {d : ℝ} (hd : 0 < d) :
    (d + 1) ^ ((d + 1) / d) = (d + 1) * (d + 1) ^ (1 / d) := by
  rw [show (d + 1) / d = 1 + 1 / d by field_simp, Real.rpow_add (by linarith), Real.rpow_one]

lemma beta_eq {d : ℝ} (hd : 0 < d) :
    betaFn d = d / (d + 1) * Real.exp (-(Real.log (d + 1) / d)) := by
  unfold betaFn
  rw [if_neg hd.ne', rpow_split hd, Real.rpow_def_of_pos (by linarith), Real.exp_neg]
  field_simp

lemma log_ratio_anti {κ d : ℝ} (hκ : 0 < κ) (hκd : κ ≤ d) :
    Real.log (d + 1) / d ≤ Real.log (κ + 1) / κ := by
  have hd : 0 < d := lt_of_lt_of_le hκ hκd
  have hc : (1 - κ / d) • Real.log 1 + (κ / d) • Real.log (d + 1) ≤
      Real.log ((1 - κ / d) • (1 : ℝ) + (κ / d) • (d + 1)) :=
    strictConcaveOn_log_Ioi.concaveOn.2 (by norm_num : (1 : ℝ) ∈ Ioi 0)
      (by simp only [mem_Ioi]; linarith)
      (by rw [sub_nonneg, div_le_one hd]; exact hκd) (by positivity) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hc
  have e : 1 - κ / d + κ / d * (d + 1) = κ + 1 := by field_simp; ring
  rw [e] at hc
  rw [div_le_div_iff₀ hd hκ]
  have := mul_le_mul_of_nonneg_left hc hd.le
  rw [show d * (κ / d * Real.log (d + 1)) = κ * Real.log (d + 1) by field_simp] at this
  linarith

lemma beta_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ betaFn d := by
  rcases hd.lt_or_eq with h | h
  · rw [beta_eq h]; positivity
  · subst h; simp [betaFn]

lemma beta_lt_one {d : ℝ} (hd : 0 ≤ d) : betaFn d < 1 := by
  rcases hd.lt_or_eq with h | h
  · rw [beta_eq h]
    have h1 : d / (d + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h2 : Real.exp (-(Real.log (d + 1) / d)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (Real.log_nonneg (by linarith)) h.le
    have h3 : 0 ≤ d / (d + 1) := by positivity
    nlinarith [Real.exp_pos (-(Real.log (d + 1) / d))]
  · subst h; simp [betaFn]

lemma beta_mono {κ d : ℝ} (hκ : 0 ≤ κ) (hκd : κ ≤ d) : betaFn κ ≤ betaFn d := by
  rcases hκ.lt_or_eq with h | h
  · have hd : 0 < d := lt_of_lt_of_le h hκd
    rw [beta_eq h, beta_eq hd]
    have h1 : κ / (κ + 1) ≤ d / (d + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h2 : Real.exp (-(Real.log (κ + 1) / κ)) ≤ Real.exp (-(Real.log (d + 1) / d)) :=
      Real.exp_le_exp.2 (neg_le_neg (log_ratio_anti h hκd))
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  · subst h; rw [show betaFn 0 = 0 by simp [betaFn]]; exact beta_nonneg hκd

/-- Smoothness of one homogeneous part (proof of Corollary 4.3). -/
lemma smooth_part {Ψ : N.Flow → ℝ} {gk : N.Flow → N.Flow} (hΨ : IsConvexPotential N.feasible Ψ gk)
    (hnn : ∀ x ∈ Set.Ici (0 : N.Flow), 0 ≤ Ψ x) {κ : ℝ} (hκ : 0 ≤ κ)
    (hhom : PosHomogeneous Ψ (κ + 1)) {x y : N.Flow} (hx : x ∈ N.feasible) (hy : y ∈ N.feasible) :
    ∑ ip, gk x ip * y ip ≤ ∑ ip, gk y ip * y ip + betaFn κ * ∑ ip, gk x ip * x ip := by
  have ex := euler hΨ.1 (κ + 1) hhom hx
  have ey := euler hΨ.1 (κ + 1) hhom hy
  have hΨy := hnn y (feas_nonneg hy)
  have hΨx := hnn x (feas_nonneg hx)
  -- `s ⟨g(x), y⟩ ≤ s^(κ+1) Ψ(y) + κ Ψ(x)` for `s > 0`
  have key : ∀ s : ℝ, 0 < s → s * ∑ ip, gk x ip * y ip ≤ s ^ (κ + 1) * Ψ y + κ * Ψ x := by
    intro s hs
    have hsy : (0 : N.Flow) ≤ s • y := smul_nonneg hs.le (feas_nonneg hy)
    have hg := grad_le_orth hΨ hx hsy
    rw [hhom s hs y (feas_nonneg hy), smul_eq_mul] at hg
    have e : ∑ ip, gk x ip * ((s • y) ip - x ip) =
        s * ∑ ip, gk x ip * y ip - ∑ ip, gk x ip * x ip := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun ip _ => by ring
    rw [e, ex] at hg
    linarith
  rcases hκ.lt_or_eq with hκp | hκ0
  · set s : ℝ := (κ + 1) ^ (1 / κ) with hsdef
    have hs : 0 < s := Real.rpow_pos_of_pos (by linarith) _
    have hsκ : s ^ κ = κ + 1 := by
      rw [hsdef, ← Real.rpow_mul (by linarith), one_div_mul_cancel hκp.ne', Real.rpow_one]
    have hs1 : s ^ (κ + 1) = (κ + 1) * s := by rw [Real.rpow_add_one hs.ne', hsκ]
    have hβ : betaFn κ = κ / ((κ + 1) * s) := by
      unfold betaFn; rw [if_neg hκp.ne', rpow_split hκp]
    have k := key s hs
    rw [hs1] at k
    rw [ey, ex, hβ]
    have e : κ / ((κ + 1) * s) * ((κ + 1) * Ψ x) = κ * Ψ x / s := by field_simp
    rw [e]
    have : ∑ ip, gk x ip * y ip ≤ (κ + 1) * Ψ y + κ * Ψ x / s := by
      rw [← mul_le_mul_iff_of_pos_left hs]
      have : s * ((κ + 1) * Ψ y + κ * Ψ x / s) = (κ + 1) * s * Ψ y + κ * Ψ x := by field_simp
      rw [this]; linarith
    linarith
  · subst hκ0
    have k := key 1 one_pos
    simp only [one_mul, zero_add, Real.one_rpow, zero_mul, add_zero] at k
    rw [ey, show betaFn 0 = 0 by simp [betaFn]]; linarith

end CarbonPricingTraffic.C43

open CarbonPricingTraffic CarbonPricingTraffic.Aux CarbonPricingTraffic.Pot2 CarbonPricingTraffic.Euler
  CarbonPricingTraffic.C43 CarbonPricingTraffic.T34P in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ∀ x ∈ N.feasible, ∀ ip, 0 ≤ g j x ip)
    (K : J → Finset ℝ) (hK : ∀ j, (K j).Nonempty) (hK0 : ∀ j, ∀ κ ∈ K j, 0 ≤ κ)
    (gk : J → ℝ → N.Flow → N.Flow) (Ψk : J → ℝ → N.Flow → ℝ)
    (hpot : ∀ j, ∀ κ ∈ K j, IsConvexPotential N.feasible (Ψk j κ) (gk j κ))
    (hnonneg : ∀ j, ∀ κ ∈ K j, ∀ x ∈ Set.Ici (0 : N.Flow), 0 ≤ Ψk j κ x)
    (hhom : ∀ j, ∀ κ ∈ K j, PosHomogeneous (Ψk j κ) (κ + 1))
    (hsum : ∀ j, ∀ x ∈ N.feasible, g j x = ∑ κ ∈ K j, gk j κ x)
    (B : J → ℝ) (hB : N.StrictlyFeasible g B) :
    N.BudgetImplementable τ g (fun j => B j / (1 - betaFn ((K j).max' (hK j)))) ∧
    ∀ Φ : N.Flow → ℝ, IsConvexPotential N.feasible Φ τ →
      (N.feasibleP (fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x)
          (fun j => ((K j).max' (hK j) + 1) * B j)).Nonempty ∧
      (∃ x, N.IsOptimalP Φ (fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x)
          (fun j => ((K j).max' (hK j) + 1) * B j) x) ∧
      (∃ price, N.IsKKTMultiplier Φ (fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x)
          (fun j => ((K j).max' (hK j) + 1) * B j) price) ∧
      ∀ price, N.IsKKTMultiplier Φ (fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x)
          (fun j => ((K j).max' (hK j) + 1) * B j) price →
        ∀ x, N.IsOptimalP Φ (fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x)
            (fun j => ((K j).max' (hK j) + 1) * B j) x →
          x ∈ N.WE τ g (fun j => ((K j).max' (hK j) + 1) * price j) ∧
            N.Respects g (fun j => ((K j).max' (hK j) + 1) * B j) x := by
  set d : J → ℝ := fun j => (K j).max' (hK j) with hddef
  have hd0 : ∀ j, 0 ≤ d j := fun j => hK0 j _ ((K j).max'_mem (hK j))
  set Ψ : J → N.Flow → ℝ := fun j x => ∑ κ ∈ K j, Ψk j κ x with hΨdef
  have hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j) := fun j =>
    sum_pot (K j) (Ψk j) (gk j) (hpot j) (g j) (hsum j)
  -- `G_j = ∑_κ (κ+1) Ψ_j^[κ]` on `F`
  have hGeq : ∀ j, ∀ x ∈ N.feasible, Inst.totalExt g j x = ∑ κ ∈ K j, (κ + 1) * Ψk j κ x := by
    intro j x hx
    rw [Inst.totalExt, pair_sum (K j) (gk j) (g j) (hsum j) hx x]
    exact Finset.sum_congr rfl fun κ hκ => euler (hpot j κ hκ).1 (κ + 1) (hhom j κ hκ) hx
  have hGc : ∀ j, ContinuousOn (Inst.totalExt g j) N.feasible := by
    intro j
    have hc : ContinuousOn (fun x => ∑ κ ∈ K j, (κ + 1) * Ψk j κ x) N.feasible :=
      continuousOn_finsetSum _ fun κ hκ => continuousOn_const.mul (pot_contOn (hpot j κ hκ).1)
    exact hc.congr fun x hx => hGeq j x hx
  have hpairnn : ∀ j, ∀ κ ∈ K j, ∀ x ∈ N.feasible, 0 ≤ ∑ ip, gk j κ x ip * x ip := by
    intro j κ hκ x hx
    rw [euler (hpot j κ hκ).1 (κ + 1) (hhom j κ hκ) hx]
    exact mul_nonneg (by linarith [hK0 j κ hκ]) (hnonneg j κ hκ x (feas_nonneg hx))
  -- `g_j` is `(1, β(d_j))`-smooth
  have hsm : ∀ j, IsSmooth N (g j) 1 (betaFn (d j)) := by
    intro j
    refine ⟨one_pos, beta_nonneg (hd0 j), beta_lt_one (hd0 j), hg j, fun x hx y hy => ?_⟩
    rw [pair_sum (K j) (gk j) (g j) (hsum j) hx y, pair_sum (K j) (gk j) (g j) (hsum j) hy y,
      pair_sum (K j) (gk j) (g j) (hsum j) hx x, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun κ hκ => ?_
    have h1 := smooth_part (hpot j κ hκ) (hnonneg j κ hκ) (hK0 j κ hκ) (hhom j κ hκ) hx hy
    have h2 := mul_le_mul_of_nonneg_right (beta_mono (hK0 j κ hκ) ((K j).le_max' κ hκ))
      (hpairnn j κ hκ x hx)
    linarith
  obtain ⟨y, hy, hyB⟩ := hB.2
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · obtain ⟨price, hp, x, hxWE, hxR⟩ := impl_pot N τ g hτ Ψ hΨ hGc (fun _ => 1)
      (fun j => betaFn (d j)) hsm B y hB.1 hy hyB
    refine ⟨fun j => div_nonneg (hB.1 j) (sub_pos.2 (beta_lt_one (hd0 j))).le, x,
      ⟨price, hp, hxWE⟩, fun j => ?_⟩
    have := hxR j
    simp only at this ⊢
    rw [div_eq_mul_inv, mul_comm]; rw [one_div] at this; exact this
  · -- `Ψ_j ≤ G_j ≤ (d_j + 1) Ψ_j` on `F`
    have hlow : ∀ j, ∀ x ∈ N.feasible, (d j + 1) * Ψ j x ≤ (d j + 1) * Inst.totalExt g j x := by
      intro j x hx
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [hd0 j])
      rw [hGeq j x hx]
      exact Finset.sum_le_sum fun κ hκ => by
        have := hnonneg j κ hκ x (feas_nonneg hx); nlinarith [hK0 j κ hκ]
    have hup : ∀ j, ∀ x ∈ N.feasible, Inst.totalExt g j x ≤ (d j + 1) * Ψ j x + 0 := by
      intro j x hx
      rw [hGeq j x hx, add_zero, Finset.mul_sum]
      exact Finset.sum_le_sum fun κ hκ => mul_le_mul_of_nonneg_right
        (by linarith [(K j).le_max' κ hκ]) (hnonneg j κ hκ x (feas_nonneg hx))
    have hstrict : ∀ j, (d j + 1) * Ψ j y < (d j + 1) * B j := fun j =>
      lt_of_le_of_lt (hlow j y hy) (mul_lt_mul_of_pos_left (hyB j) (by linarith [hd0 j]))
    have hP : (N.feasibleP (fun j x => (d j + 1) * Ψ j x + 0) (fun j => (d j + 1) * B j)).Nonempty :=
      ⟨y, hy, fun j => by simpa using (hstrict j).le⟩
    have h41 := theorem_4_1 N τ g Φ Ψ hΦ hΨ hg (fun j => d j + 1) (fun _ => 0)
      (fun j => by linarith [hd0 j]) hup (fun j => (d j + 1) * B j)
      (fun j => mul_nonneg (by linarith [hd0 j]) (hB.1 j)) hP
    have e : (fun j x => (d j + 1) * Ψ j x + 0) =
        fun j x => ((K j).max' (hK j) + 1) * ∑ κ ∈ K j, Ψk j κ x := by
      funext j x; simp [hddef, hΨdef]
    obtain ⟨price, hprice⟩ := h41.2.2 ⟨y, ⟨hy, fun j => by simpa using (hstrict j).le⟩,
      fun j _ => by simpa using hstrict j⟩
    rw [e] at h41 hP hprice
    exact ⟨hP, (h41.1 price hprice).1, ⟨price, hprice⟩, fun p hp x hx => (h41.1 p hp).2 x hx⟩
