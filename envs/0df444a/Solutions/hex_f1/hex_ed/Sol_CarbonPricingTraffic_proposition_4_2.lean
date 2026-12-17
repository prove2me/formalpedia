-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:08:18.699153+00:00
-- url     : https://prove2.me/submissions/bcdf17ac-abe2-4e81-aee9-31cc0b64ac1c

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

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

namespace CarbonPricingTraffic.P42

open Filter Topology Set CarbonPricingTraffic.Pot

variable {ι : Type} [Fintype ι]

lemma huniq : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  have hint : (interior (Set.Ici (0 : ι → ℝ))).Nonempty := by
    refine ⟨fun _ => 1, mem_interior.2 ⟨Set.pi Set.univ fun _ => Set.Ioi 0, ?_, ?_, ?_⟩⟩
    · intro y hy ip; exact le_of_lt (hy ip (Set.mem_univ _))
    · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
    · intro ip _; simp
  exact uniqueDiffOn_convex (convex_Ici 0) hint

lemma hint : (interior (Set.Ici (0 : ι → ℝ))).Nonempty := by
  refine ⟨fun _ => 1, mem_interior.2 ⟨Set.pi Set.univ fun _ => Set.Ioi 0, ?_, ?_, ?_⟩⟩
  · intro y hy ip; exact le_of_lt (hy ip (Set.mem_univ _))
  · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  · intro ip _; simp

lemma fd_apply {Φ : (ι → ℝ) → ℝ} {c : (ι → ℝ) → ι → ℝ} (hΦ : HasPotentialOn (Ici 0) Φ c)
    {x : ι → ℝ} (hx : 0 ≤ x) (v : ι → ℝ) :
    fderivWithin ℝ Φ (Ici 0) x v = ∑ a, c x a * v a := by
  rw [grad_apply Φ (c x) x (hΦ.2 x hx) v]

lemma grad_le {Φ : (ι → ℝ) → ℝ} {c : (ι → ℝ) → ι → ℝ} (hΦ : HasPotentialOn (Ici 0) Φ c)
    (hconv : ConvexOn ℝ (Ici 0) Φ) {x z : ι → ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    ∑ a, c x a * (z a - x a) ≤ Φ z - Φ x := by
  have hs := slope_tendsto Φ hΦ.1 hx hz
  rw [fd_apply hΦ hx] at hs
  simp only [Pi.sub_apply] at hs
  refine le_of_tendsto hs ?_
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t ht
  rw [div_le_iff₀ ht.1]
  have hc := hconv.2 (x := x) (y := z) hx hz (sub_nonneg.2 ht.2) ht.1.le (by ring)
  have e : (1 - t) • x + t • z = x + t • (z - x) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  nlinarith

lemma mono {Φ : (ι → ℝ) → ℝ} {c : (ι → ℝ) → ι → ℝ} (hΦ : HasPotentialOn (Ici 0) Φ c)
    (hconv : ConvexOn ℝ (Ici 0) Φ) {x z : ι → ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 ≤ ∑ a, (c x a - c z a) * (x a - z a) := by
  have h1 := grad_le hΦ hconv hx hz
  have h2 := grad_le hΦ hconv hz hx
  have e : ∑ a, (c x a - c z a) * (x a - z a) =
      -(∑ a, c x a * (z a - x a)) - ∑ a, c z a * (x a - z a) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]; linarith

/-- One-sided difference quotients of `g` along a direction into the orthant. -/
lemma vec_slope {g : (ι → ℝ) → ι → ℝ} (hg : DifferentiableOn ℝ g (Ici 0)) {x u : ι → ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) :
    Tendsto (fun t : ℝ => t⁻¹ • (g (x + t • u) - g x)) (𝓝[>] 0)
      (𝓝 (fderivWithin ℝ g (Ici 0) x u)) := by
  have hF := (hg x hx).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun t : ℝ => x + t • u) u (Ici 0) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
    simpa using this.hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => x + t • u) (Ici 0) (Ici 0) := fun t ht =>
    add_nonneg hx (smul_nonneg ht hu)
  have hc := hF.comp_hasDerivWithinAt_of_eq 0 hl hmaps (by simp)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hc
  have e : Ici (0:ℝ) \ {0} = Ioi 0 := by
    ext t; simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    constructor
    · rintro ⟨h0, hne⟩; exact lt_of_le_of_ne h0 (Ne.symm hne)
    · intro h; exact ⟨h.le, h.ne'⟩
  rw [e] at hc
  refine hc.congr' (Eventually.of_forall fun t => ?_)
  simp [slope_def_module, Function.comp]

/-- Forward: homogeneity of the potential passes to the gradient. -/
lemma grad_hom {Ψ : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} (hΨ : HasPotentialOn (Ici 0) Ψ g)
    {κ : ℝ} (hhom : PosHomogeneous Ψ (κ + 1)) : PosHomogeneous g κ := by
  intro α hα x hx
  have hx' : (0 : ι → ℝ) ≤ x := hx
  have hαx : (0 : ι → ℝ) ≤ α • x := smul_nonneg hα.le hx'
  let S : (ι → ℝ) →L[ℝ] (ι → ℝ) := α • ContinuousLinearMap.id ℝ (ι → ℝ)
  have h1 : HasFDerivWithinAt (fun y => Ψ (α • y))
      ((fderivWithin ℝ Ψ (Ici 0) (α • x)).comp S) (Ici 0) x := by
    have hΨd := (hΨ.1 (α • x) hαx).hasFDerivWithinAt
    have hS : HasFDerivWithinAt (fun y : ι → ℝ => α • y) S (Ici 0) x :=
      S.hasFDerivAt.hasFDerivWithinAt
    exact hΨd.comp x hS fun y hy => smul_nonneg hα.le (show (0 : ι → ℝ) ≤ y from hy)
  have h2 : HasFDerivWithinAt (fun y => α ^ (κ + 1) * Ψ y)
      (α ^ (κ + 1) • fderivWithin ℝ Ψ (Ici 0) x) (Ici 0) x :=
    (hΨ.1 x hx').hasFDerivWithinAt.const_mul _
  have h1' : HasFDerivWithinAt (fun y => α ^ (κ + 1) * Ψ y)
      ((fderivWithin ℝ Ψ (Ici 0) (α • x)).comp S) (Ici 0) x :=
    h1.congr (fun y hy => by simp only [hhom α hα y hy, smul_eq_mul])
      (by simp only [hhom α hα x hx, smul_eq_mul])
  have heq := (huniq x hx').eq h1' h2
  funext a
  classical
  have := congrArg (fun L => L (Pi.single a 1)) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, S,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at this
  rw [fd_apply hΨ hαx, fd_apply hΨ hx'] at this
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  have hα1 : α ^ (κ + 1) = α ^ κ * α := Real.rpow_add_one hα.ne' κ
  rw [hα1] at this
  have := mul_right_cancel₀ hα.ne' (by linarith [this] : g (α • x) a * α = α ^ κ * g x a * α)
  exact this

end CarbonPricingTraffic.P42

namespace CarbonPricingTraffic.P42

open Filter Topology Set CarbonPricingTraffic.Pot

variable {ι : Type} [Fintype ι]

/-- The linear map sending a vector `c` to the functional `w ↦ ∑ c_a w_a`. -/
noncomputable def toDual : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) :=
  ∑ a : ι, (ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ)

lemma toDual_apply (c w : ι → ℝ) : toDual c w = ∑ a, c a * w a := by
  simp [toDual, ContinuousLinearMap.sum_apply]

lemma fd_eq_toDual {Ψ : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} (hΨ : HasPotentialOn (Ici 0) Ψ g)
    {x : ι → ℝ} (hx : 0 ≤ x) : fderivWithin ℝ Ψ (Ici 0) x = toDual (g x) := by
  ext w; rw [fd_apply hΨ hx, toDual_apply]

/-- Forward: the Jacobian of a gradient is symmetric. -/
lemma jac_symm {Ψ : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} (hΨ : HasPotentialOn (Ici 0) Ψ g)
    (hg : DifferentiableOn ℝ g (Ici 0)) {x : ι → ℝ} (hx : 0 ≤ x) (v w : ι → ℝ) :
    ∑ a, fderivWithin ℝ g (Ici 0) x v a * w a = ∑ a, fderivWithin ℝ g (Ici 0) x w a * v a := by
  have hf : ∀ y ∈ interior (Ici (0 : ι → ℝ)), HasFDerivAt Ψ (toDual (g y)) y := by
    intro y hy
    have hyO : (0 : ι → ℝ) ≤ y := interior_subset hy
    have := (hΨ.1 y hyO).hasFDerivWithinAt
    rw [fd_eq_toDual hΨ hyO] at this
    exact this.hasFDerivAt (mem_interior_iff_mem_nhds.1 hy)
  have hx2 : HasFDerivWithinAt (fun y => toDual (g y)) (toDual.comp (fderivWithin ℝ g (Ici 0) x))
      (interior (Ici 0)) x :=
    (toDual.hasFDerivAt.comp_hasFDerivWithinAt x (hg x hx).hasFDerivWithinAt).mono interior_subset
  have := (convex_Ici (0 : ι → ℝ)).second_derivative_within_at_symmetric hint hf hx hx2 v w
  simpa [toDual_apply] using this

/-- Forward: the Jacobian of the gradient of a convex function is positive semidefinite. -/
lemma jac_psd {Ψ : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} (hΨ : HasPotentialOn (Ici 0) Ψ g)
    (hconv : ConvexOn ℝ (Ici 0) Ψ) (hg : DifferentiableOn ℝ g (Ici 0)) {x : ι → ℝ} (hx : 0 ≤ x)
    (v : ι → ℝ) : 0 ≤ ∑ a, v a * fderivWithin ℝ g (Ici 0) x v a := by
  set m : ℝ := ∑ a, |v a| with hm
  set w : ι → ℝ := fun _ => m
  have hw : 0 ≤ w := fun a => Finset.sum_nonneg fun b _ => abs_nonneg (v b)
  have hwv : 0 ≤ w + v := fun a => by
    have h1 : |v a| ≤ m := Finset.single_le_sum (f := fun b => |v b|) (fun b _ => abs_nonneg _)
      (Finset.mem_univ a)
    simp only [Pi.add_apply, Pi.zero_apply, w]
    linarith [neg_abs_le (v a)]
  have l1 := vec_slope hg hx hwv
  have l2 := vec_slope hg hx hw
  have hlim : Tendsto (fun t : ℝ => ∑ a, v a * (t⁻¹ • (g (x + t • (w + v)) - g x) -
      t⁻¹ • (g (x + t • w) - g x)) a) (𝓝[>] 0)
      (𝓝 (∑ a, v a * (fderivWithin ℝ g (Ici 0) x (w + v) - fderivWithin ℝ g (Ici 0) x w) a)) := by
    refine tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul ?_
    exact ((continuous_apply a).tendsto _).comp (l1.sub l2)
  rw [map_add, add_sub_cancel_left] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have hmon := mono hΨ hconv (add_nonneg hx (smul_nonneg ht0.le hwv))
    (add_nonneg hx (smul_nonneg ht0.le hw))
  have e : ∀ a, (x + t • (w + v)) a - (x + t • w) a = t * v a := fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [e] at hmon
  have e2 : ∑ a, v a * (t⁻¹ • (g (x + t • (w + v)) - g x) - t⁻¹ • (g (x + t • w) - g x)) a =
      t⁻¹ * t⁻¹ * ∑ a, (g (x + t • (w + v)) a - g (x + t • w) a) * (t * v a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [e2]; positivity

/-- Forward, `κ = 0`: a nonnegative potential homogeneous of degree `1` has a nonnegative gradient. -/
lemma grad_nonneg_deg1 {Ψ : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ} (hΨ : HasPotentialOn (Ici 0) Ψ g)
    (hnn : ∀ x ∈ Ici (0 : ι → ℝ), 0 ≤ Ψ x) (hhom : PosHomogeneous Ψ (0 + 1))
    (hg : DifferentiableOn ℝ g (Ici 0)) {x : ι → ℝ} (hx : 0 ≤ x) (a : ι) : 0 ≤ g x a := by
  classical
  have hghom := grad_hom hΨ hhom
  -- `Ψ 0 = 0`
  have hΨ0 : Ψ 0 = 0 := by
    have h := hhom 2 two_pos 0 (le_refl (0 : ι → ℝ))
    simp only [smul_zero, zero_add, Real.rpow_one, smul_eq_mul] at h
    linarith
  -- `g 0 a = Ψ (e_a) ≥ 0`
  set e : ι → ℝ := Pi.single a 1
  have he : (0 : ι → ℝ) ≤ e := fun b => by simp only [e, Pi.single_apply]; split_ifs <;> norm_num
  have hs := slope_tendsto Ψ hΨ.1 (le_refl (0 : ι → ℝ)) he
  rw [fd_apply hΨ (le_refl _)] at hs
  have hg0 : g 0 a = Ψ e := by
    have hconst : Tendsto (fun t : ℝ => (Ψ (0 + t • (e - 0)) - Ψ 0) / t) (𝓝[>] 0) (𝓝 (Ψ e)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0:ℝ) < t := ht
      simp only [sub_zero, zero_add, hΨ0, hhom t ht0 e he, Real.rpow_one, smul_eq_mul]
      field_simp
    have := tendsto_nhds_unique hs hconst
    simpa [e, Pi.single_apply] using this
  -- `g x = g 0` by homogeneity of degree `0` and continuity at `0`
  have hgc : ContinuousWithinAt g (Ici 0) 0 := (hg 0 (le_refl (0 : ι → ℝ))).continuousWithinAt
  have ht : Tendsto (fun s : ℝ => s • x) (𝓝[>] 0) (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact smul_nonneg (le_of_lt hs) hx
  have hlim := hgc.tendsto.comp ht
  have hgx : g x = g 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [Function.comp, hghom s hs x hx]
  rw [hgx, hg0]; exact hnn e he

end CarbonPricingTraffic.P42

namespace CarbonPricingTraffic.P42

open Filter Topology Set CarbonPricingTraffic.Pot

variable {ι : Type} [Fintype ι]

/-- Euler's identity for a positively homogeneous field: `Jg(x) x = κ g(x)`. -/
lemma euler_g {g : (ι → ℝ) → ι → ℝ} (hg : DifferentiableOn ℝ g (Ici 0)) {κ : ℝ}
    (hhom : PosHomogeneous g κ) {x : ι → ℝ} (hx : 0 ≤ x) :
    fderivWithin ℝ g (Ici 0) x x = κ • g x := by
  have hF := (hg x hx).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun a : ℝ => a • x) x (Ioi 0) 1 := by
    have := ((hasDerivAt_id (1 : ℝ)).smul_const x).hasDerivWithinAt (s := Ioi 0)
    simpa using this
  have hmaps : MapsTo (fun a : ℝ => a • x) (Ioi 0) (Ici 0) := fun a ha =>
    smul_nonneg (le_of_lt ha) hx
  have h1 : HasDerivAt (g ∘ fun a : ℝ => a • x) (fderivWithin ℝ g (Ici 0) x x) 1 :=
    (hF.comp_hasDerivWithinAt_of_eq 1 hl hmaps (by simp)).hasDerivAt (Ioi_mem_nhds one_pos)
  have h2 : HasDerivAt (fun a : ℝ => a ^ κ • g x) ((κ * 1 ^ (κ - 1)) • g x) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).smul_const (g x)
  have heq : (g ∘ fun a : ℝ => a • x) =ᶠ[𝓝 1] fun a => a ^ κ • g x := by
    filter_upwards [Ioi_mem_nhds one_pos] with a ha
    simp only [Function.comp, hhom a ha x hx]
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [this]; simp

/-- Symmetry on a basis gives symmetry of the bilinear form. -/
lemma symm_general [DecidableEq ι] (D : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (h : ∀ a b, D (Pi.single a 1) b = D (Pi.single b 1) a) (v w : ι → ℝ) :
    ∑ a, D v a * w a = ∑ a, D w a * v a := by
  have hD : ∀ u : ι → ℝ, ∀ a, D u a = ∑ c, u c * D (Pi.single c 1) a := by
    intro u a
    have hu : u = ∑ c, u c • (Pi.single c (1 : ℝ) : ι → ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hD v, hD w, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [h c a]; ring

/-- The candidate potential `Ψ(x) = ⟨g(x), x⟩ / (κ + 1)` (8). -/
noncomputable def candPot (g : (ι → ℝ) → ι → ℝ) (κ : ℝ) (x : ι → ℝ) : ℝ :=
  (κ + 1)⁻¹ * ∑ a, g x a * x a

lemma candPot_hasFDeriv {g : (ι → ℝ) → ι → ℝ} (hg : DifferentiableOn ℝ g (Ici 0)) (κ : ℝ)
    {x : ι → ℝ} (hx : 0 ≤ x) :
    HasFDerivWithinAt (candPot g κ)
      ((κ + 1)⁻¹ • ∑ a : ι, (g x a • (ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ) +
        x a • (ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ).comp (fderivWithin ℝ g (Ici 0) x)))
      (Ici 0) x := by
  have hga : ∀ a, HasFDerivWithinAt (fun y => g y a)
      ((ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ).comp (fderivWithin ℝ g (Ici 0) x)) (Ici 0) x :=
    fun a => (hasFDerivWithinAt_pi'.1 (hg x hx).hasFDerivWithinAt) a
  have hxa : ∀ a, HasFDerivWithinAt (fun y : ι → ℝ => y a)
      (ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ) (Ici 0) x :=
    fun a => (hasFDerivAt_apply a x).hasFDerivWithinAt
  have hsum : HasFDerivWithinAt (fun y => ∑ a, g y a * y a)
      (∑ a : ι, (g x a • (ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ) +
        x a • (ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ).comp (fderivWithin ℝ g (Ici 0) x)))
      (Ici 0) x :=
    HasFDerivWithinAt.fun_sum fun a _ => (hga a).mul (hxa a)
  exact hsum.const_mul (κ + 1)⁻¹

lemma candPot_fd_apply {g : (ι → ℝ) → ι → ℝ} (hg : DifferentiableOn ℝ g (Ici 0)) (κ : ℝ)
    {x : ι → ℝ} (hx : 0 ≤ x) (v : ι → ℝ) :
    fderivWithin ℝ (candPot g κ) (Ici 0) x v =
      (κ + 1)⁻¹ * (∑ a, g x a * v a + ∑ a, x a * fderivWithin ℝ g (Ici 0) x v a) := by
  rw [(candPot_hasFDeriv hg κ hx).fderivWithin (huniq x hx)]
  simp [ContinuousLinearMap.sum_apply, Finset.sum_add_distrib, mul_add]

/-- Backward: `Ψ` of (8) is a potential of `g`. -/
lemma candPot_pot {g : (ι → ℝ) → ι → ℝ} (hg : DifferentiableOn ℝ g (Ici 0)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hhom : PosHomogeneous g κ)
    (hsym : ∀ x ∈ Ici (0 : ι → ℝ), ∀ v w : ι → ℝ,
      ∑ a, fderivWithin ℝ g (Ici 0) x v a * w a = ∑ a, fderivWithin ℝ g (Ici 0) x w a * v a) :
    HasPotentialOn (Ici 0) (candPot g κ) g := by
  classical
  refine ⟨fun x hx => (candPot_hasFDeriv hg κ hx).differentiableWithinAt, fun x hx b => ?_⟩
  rw [candPot_fd_apply hg κ hx]
  have h1 : ∑ a, g x a * (Pi.single b (1 : ℝ) : ι → ℝ) a = g x b := by
    simp [Pi.single_apply]
  have h2 : ∑ a, x a * fderivWithin ℝ g (Ici 0) x (Pi.single b 1) a = κ * g x b := by
    have := hsym x hx (Pi.single b 1) x
    rw [euler_g hg hhom hx] at this
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [← this]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [h1, h2]
  field_simp
  ring

/-- Backward: `Ψ` of (8) is convex when the Jacobian is positive semidefinite. -/
lemma candPot_convex {g : (ι → ℝ) → ι → ℝ} (hg : DifferentiableOn ℝ g (Ici 0)) {κ : ℝ}
    (hpot : HasPotentialOn (Ici 0) (candPot g κ) g)
    (hpsd : ∀ x ∈ Ici (0 : ι → ℝ), ∀ v : ι → ℝ, 0 ≤ ∑ a, v a * fderivWithin ℝ g (Ici 0) x v a) :
    ConvexOn ℝ (Ici 0) (candPot g κ) := by
  refine ⟨convex_Ici 0, fun a ha b hb θ1 θ2 h1 h2 hθ => ?_⟩
  have ha' : (0 : ι → ℝ) ≤ a := ha
  have hb' : (0 : ι → ℝ) ≤ b := hb
  set p : ℝ → ι → ℝ := fun t => a + t • (b - a) with hp
  have hpO : ∀ t ∈ Icc (0 : ℝ) 1, (0 : ι → ℝ) ≤ p t := fun t ht => line_mem ha' hb' ht.1 ht.2
  have hpd : ∀ t : ℝ, HasDerivAt p (b - a) t := fun t => by
    have h := ((hasDerivAt_id t).smul_const (b - a)).const_add a
    simp only [id, one_smul] at h
    exact h
  set ψ : ℝ → ℝ := fun t => candPot g κ (p t)
  set ψ' : ℝ → ℝ := fun t => ∑ c, g (p t) c * (b - a) c
  set ψ'' : ℝ → ℝ := fun t => ∑ c, fderivWithin ℝ g (Ici 0) (p t) (b - a) c * (b - a) c
  have hint : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  have hmaps : MapsTo p (Ioo 0 1) (Ici 0) := fun t ht => hpO t ⟨ht.1.le, ht.2.le⟩
  have hcv : ConvexOn ℝ (Icc 0 1) ψ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := ψ') (f'' := ψ'') (convex_Icc 0 1) ?_ ?_ ?_ ?_
    · exact (hpot.1.continuousOn).comp (continuous_const.add
        (continuous_id.smul continuous_const)).continuousOn fun t ht => hpO t ht
    · rw [hint]; intro t ht
      have hF := (hpot.1 (p t) (hmaps ht)).hasFDerivWithinAt
      have := hF.comp_hasDerivWithinAt_of_eq t (hpd t).hasDerivWithinAt hmaps rfl
      rw [fd_apply hpot (hmaps ht)] at this
      exact this
    · rw [hint]; intro t ht
      have hF := (hg (p t) (hmaps ht)).hasFDerivWithinAt
      have hc := hF.comp_hasDerivWithinAt_of_eq t (hpd t).hasDerivWithinAt hmaps rfl
      rw [hasDerivWithinAt_pi] at hc
      exact HasDerivWithinAt.fun_sum fun c _ => (hc c).mul_const _
    · rw [hint]; intro t ht
      have := hpsd (p t) (hmaps ht) (b - a)
      simp only [ψ'']
      rw [show ∑ c, fderivWithin ℝ g (Ici 0) (p t) (b - a) c * (b - a) c =
        ∑ c, (b - a) c * fderivWithin ℝ g (Ici 0) (p t) (b - a) c from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _]
      exact this
  have hc := hcv.2 (x := 0) (y := 1) ⟨le_refl _, zero_le_one⟩ ⟨zero_le_one, le_refl _⟩ h1 h2 hθ
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, ψ, hp] at hc
  have e0 : a + (0 : ℝ) • (b - a) = a := by simp
  have e1 : a + (1 : ℝ) • (b - a) = b := by simp
  have eθ : a + θ2 • (b - a) = θ1 • a + θ2 • b := by
    rw [show θ1 = 1 - θ2 by linarith]; ext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e0, e1, eθ] at hc
  simpa [smul_eq_mul] using hc

end CarbonPricingTraffic.P42

open CarbonPricingTraffic CarbonPricingTraffic.P42 Set in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (g : (ι → ℝ) → ι → ℝ)
    (hg : DifferentiableOn ℝ g (Set.Ici 0)) (κ : ℝ) (hκ : 0 ≤ κ) :
    (∃ Ψ : (ι → ℝ) → ℝ, HasPotentialOn (Set.Ici 0) Ψ g ∧ ConvexOn ℝ (Set.Ici 0) Ψ ∧
        (∀ x ∈ Set.Ici (0 : ι → ℝ), 0 ≤ Ψ x) ∧ PosHomogeneous Ψ (κ + 1)) ↔
      (PosHomogeneous g κ ∧
        (∀ x ∈ Set.Ici (0 : ι → ℝ), ∀ a b : ι,
          fderivWithin ℝ g (Set.Ici 0) x (Pi.single a 1) b =
            fderivWithin ℝ g (Set.Ici 0) x (Pi.single b 1) a) ∧
        (∀ x ∈ Set.Ici (0 : ι → ℝ), ∀ v : ι → ℝ,
          0 ≤ ∑ a, v a * fderivWithin ℝ g (Set.Ici 0) x v a) ∧
        (κ = 0 → ∀ x ∈ Set.Ici (0 : ι → ℝ), ∀ a, 0 ≤ g x a)) := by
  constructor
  · rintro ⟨Ψ, hpot, hconv, hnn, hhom⟩
    refine ⟨grad_hom hpot hhom, fun x hx a b => ?_, fun x hx v => jac_psd hpot hconv hg hx v,
      fun h0 x hx a => ?_⟩
    · have := jac_symm hpot hg hx (Pi.single a 1) (Pi.single b 1)
      simpa [Pi.single_apply] using this
    · subst h0
      exact grad_nonneg_deg1 hpot hnn hhom hg hx a
  · rintro ⟨hgh, hsym, hpsd, hnn0⟩
    have hsym' : ∀ x ∈ Ici (0 : ι → ℝ), ∀ v w : ι → ℝ,
        ∑ a, fderivWithin ℝ g (Ici 0) x v a * w a = ∑ a, fderivWithin ℝ g (Ici 0) x w a * v a :=
      fun x hx v w => symm_general (fderivWithin ℝ g (Ici 0) x) (hsym x hx) v w
    have hpot := candPot_pot hg hκ hgh hsym'
    have hconv := candPot_convex hg hpot hpsd
    have hhomΨ : PosHomogeneous (candPot g κ) (κ + 1) := by
      intro α hα x hx
      unfold candPot
      rw [hgh α hα x hx, Real.rpow_add_one hα.ne', smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    refine ⟨candPot g κ, hpot, hconv, fun x hx => ?_, hhomΨ⟩
    rcases hκ.lt_or_eq with hκp | h0
    · have hx' : (0 : ι → ℝ) ≤ x := hx
      have h0Ψ : candPot g κ 0 = 0 := by simp [candPot]
      have hc := hconv.2 (x := (0 : ι → ℝ)) (y := x) (le_refl (0 : ι → ℝ)) hx
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_zero, zero_add, h0Ψ, mul_zero, smul_eq_mul] at hc
      rw [hhomΨ (1 / 2) (by norm_num) x hx, smul_eq_mul] at hc
      have hlt : (1 / 2 : ℝ) ^ (κ + 1) < (1 / 2) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
      rw [Real.rpow_one] at hlt
      nlinarith
    · unfold candPot
      rw [← h0]
      have : 0 ≤ ∑ a, g x a * x a := Finset.sum_nonneg fun a _ =>
        mul_nonneg (hnn0 h0.symm x hx a) (hx a)
      simpa using this
