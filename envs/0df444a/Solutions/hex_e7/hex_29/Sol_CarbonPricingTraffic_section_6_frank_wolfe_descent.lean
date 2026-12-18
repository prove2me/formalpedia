-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_frank_wolfe_descent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:35:12.547473+00:00
-- url     : https://prove2.me/submissions/f094f658-f663-4031-a14c-b6a52ab4b4b5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_00.hex_59.Thm_CarbonPricingTraffic_section_6_frank_wolfe_gap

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

open CarbonPricingTraffic CarbonPricingTraffic.Aux CarbonPricingTraffic.Pot2 in
theorem solution (N : Inst) (c : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : HasPotentialOn N.feasible Φ c) (x : N.Flow) (hx : x ∈ N.feasible)
    (hnw : ¬ N.IsWardrop c x) :
    ∃ y ∈ N.feasible, (∀ ip : N.Path, 0 < y ip → ∀ q : N.P ip.1, c x ip ≤ c x ⟨ip.1, q⟩) ∧
      ∑ ip, c x ip * (y ip - x ip) < 0 ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
        x + s • (y - x) ∈ N.feasible ∧ Φ (x + s • (y - x)) < Φ x := by
  classical
  have hfw := section_6_frank_wolfe_gap N c x hx
  obtain ⟨-, -, hgap0, hgapW, -⟩ := hfw
  set μ : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    with hμ
  have hsel : ∀ i, ∃ q : N.P i, c x ⟨i, q⟩ = μ i := by
    intro i
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := N.P i))
      (fun p : N.P i => c x ⟨i, p⟩)
    exact ⟨q, hq.symm⟩
  choose q hq using hsel
  let y : N.Flow := fun ip => if ip.2 = q ip.1 then N.d ip.1 else 0
  have hy : y ∈ N.feasible := by
    refine ⟨fun ip => ?_, fun i => ?_⟩
    · simp only [y]; split_ifs
      · exact (N.d_pos _).le
      · exact le_refl _
    · simp [y]
  have hyv : ∑ ip, c x ip * y ip = ∑ i, N.d i * μ i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [y]
    rw [Finset.sum_eq_single (q i)]
    · simp only [if_true]; rw [hq i]; ring
    · intro p _ hp; simp [hp]
    · simp
  have hgpos : 0 < ∑ ip, c x ip * x ip - ∑ i, N.d i * μ i := by
    rcases eq_or_lt_of_le hgap0 with h | h
    · exact absurd (hgapW.1 h.symm) hnw
    · exact h
  have hneg : ∑ ip, c x ip * (y ip - x ip) < 0 := by
    have e : ∑ ip, c x ip * (y ip - x ip) = ∑ ip, c x ip * y ip - ∑ ip, c x ip * x ip := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, hyv]; linarith
  have hcheap : ∀ ip : N.Path, 0 < y ip → ∀ q' : N.P ip.1, c x ip ≤ c x ⟨ip.1, q'⟩ := by
    rintro ⟨i, p⟩ hp q'
    have hpq : p = q i := by
      by_contra h
      simp only [y, h, if_false] at hp
      exact lt_irrefl 0 hp
    subst hpq
    rw [hq i]
    exact Finset.inf'_le (fun p : N.P i => c x ⟨i, p⟩) (Finset.mem_univ q')
  refine ⟨y, hy, hcheap, hneg, ?_⟩
  have hslope := pot_slope hΦ hx hy
  have hev : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), (Φ (x + s • (y - x)) - Φ x) / s < 0 :=
    hslope.eventually (eventually_lt_nhds hneg)
  obtain ⟨ε, hε, hεP⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.1 hev
  refine ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun s hs0 hs1 => ?_⟩
  have hsε : s < ε := lt_of_le_of_lt (le_trans hs1 (min_le_left _ _)) (by linarith)
  have h := hεP ⟨hs0, hsε⟩
  refine ⟨line_feas hx hy hs0.le (le_trans hs1 (min_le_right _ _)), ?_⟩
  have := (div_neg_iff.1 h)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith
