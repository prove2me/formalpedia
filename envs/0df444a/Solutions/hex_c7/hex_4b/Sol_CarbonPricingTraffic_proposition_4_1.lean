-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:44:34.37415+00:00
-- url     : https://prove2.me/submissions/f1540501-c7e0-4bdc-ac54-a615916b59ce

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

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

namespace CarbonPricingTraffic.P41

open Filter Topology Set

variable {ι : Type} [Fintype ι]

theorem lin_sum [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ a, v a * L (Pi.single a 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show Pi.single a (v a) = v a • (Pi.single a (1:ℝ) : ι → ℝ) by rw [← Pi.single_smul]; simp,
    map_smul, smul_eq_mul]

theorem line_mem {x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ Ici (0 : ι → ℝ) := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
  have h1 : 0 ≤ x i := hx i
  have h2 : 0 ≤ y i := hy i
  nlinarith [mul_nonneg ht.1 h2, mul_nonneg (sub_nonneg.2 ht.2) h1]

theorem dir_deriv (Φ : (ι → ℝ) → ℝ) {x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : DifferentiableWithinAt ℝ Φ (Ici 0) x) :
    HasDerivWithinAt (fun t : ℝ => Φ (x + t • (y - x))) (fderivWithin ℝ Φ (Ici 0) x (y - x))
      (Icc 0 1) 0 := by
  have hL : HasDerivWithinAt (fun t : ℝ => x + t • (y - x)) (y - x) (Icc 0 1) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    simpa using this.hasDerivWithinAt
  exact hd.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0 hL
    (fun t ht => line_mem hx hy ht) (by simp)

theorem slope_lim {g : ℝ → ℝ} {D : ℝ} (hg : HasDerivWithinAt g D (Icc 0 1) 0) {C : ℝ}
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, slope g 0 t ≤ C) : D ≤ C := by
  have hT := hasDerivWithinAt_iff_tendsto_slope.1 hg
  rw [Icc_sdiff_left] at hT
  have := left_nhdsWithin_Ioc_neBot (zero_lt_one : (0 : ℝ) < 1)
  exact le_of_tendsto hT (eventually_nhdsWithin_of_forall h)

theorem slope_lim' {g : ℝ → ℝ} {D : ℝ} (hg : HasDerivWithinAt g D (Icc 0 1) 0) {C : ℝ}
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, C ≤ slope g 0 t) : C ≤ D := by
  have hT := hasDerivWithinAt_iff_tendsto_slope.1 hg
  rw [Icc_sdiff_left] at hT
  have := left_nhdsWithin_Ioc_neBot (zero_lt_one : (0 : ℝ) < 1)
  exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall h)

end CarbonPricingTraffic.P41

open CarbonPricingTraffic CarbonPricingTraffic.P41 Set in
theorem solution (N : Inst) (c : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ c) :
    (∀ x ∈ N.feasible, N.IsWardrop c x ↔ ∀ y ∈ N.feasible, Φ x ≤ Φ y) ∧
      (∃ x, N.IsWardrop c x) ∧ Convex ℝ {x | N.IsWardrop c x} := by
  classical
  obtain ⟨⟨hdiff, hgrad⟩, hconv⟩ := hΦ
  have hF0 : ∀ x ∈ N.feasible, (0 : N.Flow) ≤ x := fun x hx => hx.1
  have hderiv : ∀ x ∈ N.feasible, ∀ v : N.Flow,
      fderivWithin ℝ Φ (Ici 0) x v = ∑ ip, c x ip * v ip := by
    intro x hx v
    rw [lin_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm]
    congr 1
    convert hgrad x hx a
  have hmin_iff : ∀ x ∈ N.feasible,
      (∀ y ∈ N.feasible, Φ x ≤ Φ y) ↔ ∀ y ∈ N.feasible, 0 ≤ ∑ ip, c x ip * (y ip - x ip) := by
    intro x hx
    constructor
    · intro hmin y hy
      have hD := dir_deriv Φ (hF0 x hx) (hF0 y hy) (hdiff x (hF0 x hx))
      rw [hderiv x hx] at hD
      refine slope_lim' hD fun t ht => ?_
      rw [slope_def_field]
      simp only [sub_zero, zero_smul, add_zero]
      have hmem : x + t • (y - x) ∈ N.feasible := by
        have := (Aux.feasible_convex N) hx hy (sub_nonneg.2 ht.2) ht.1.le (by ring)
        convert this using 1
        funext ip; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      exact div_nonneg (sub_nonneg.2 (hmin _ hmem)) ht.1.le
    · intro hvi y hy
      have hD := dir_deriv Φ (hF0 x hx) (hF0 y hy) (hdiff x (hF0 x hx))
      rw [hderiv x hx] at hD
      have hle := slope_lim hD (C := Φ y - Φ x) fun t ht => by
        rw [slope_def_field]
        simp only [sub_zero, zero_smul, add_zero]
        rw [div_le_iff₀ ht.1]
        have hc := hconv.2 (hF0 x hx) (hF0 y hy) (sub_nonneg.2 ht.2) ht.1.le (by ring)
        have he : (1 - t) • x + t • y = x + t • (y - x) := by
          funext ip; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        rw [he, smul_eq_mul, smul_eq_mul] at hc
        nlinarith
      have := hvi y hy
      simp only [Pi.sub_apply] at hle
      linarith
  have hiff : ∀ x ∈ N.feasible, N.IsWardrop c x ↔ ∀ y ∈ N.feasible, Φ x ≤ Φ y := fun x hx =>
    (lemma_3_1 N c x hx).trans (hmin_iff x hx).symm
  have hWF : ∀ x, N.IsWardrop c x → x ∈ N.feasible := fun x hx => hx.1
  refine ⟨hiff, ?_, ?_⟩
  · have hcont : ContinuousOn Φ N.feasible := hdiff.continuousOn.mono fun x hx => hF0 x hx
    obtain ⟨x, hx, hxmin⟩ := (Aux.feasible_compact N).exists_isMinOn (Aux.feasible_nonempty N) hcont
    exact ⟨x, (hiff x hx).2 fun y hy => hxmin hy⟩
  · intro x₁ h₁ x₂ h₂ a b ha hb hab
    have hx₁ := hWF _ h₁
    have hx₂ := hWF _ h₂
    have m₁ := (hiff _ hx₁).1 h₁
    have m₂ := (hiff _ hx₂).1 h₂
    have hz : a • x₁ + b • x₂ ∈ N.feasible := Aux.feasible_convex N hx₁ hx₂ ha hb hab
    refine (hiff _ hz).2 fun y hy => ?_
    have hc := hconv.2 (hF0 _ hx₁) (hF0 _ hx₂) ha hb hab
    have e₁ := m₁ x₂ hx₂
    have e₂ := m₂ x₁ hx₁
    have := m₁ y hy
    have hq : Φ x₂ = Φ x₁ := le_antisymm e₂ e₁
    rw [hq, smul_eq_mul, smul_eq_mul] at hc
    have : a * Φ x₁ + b * Φ x₁ = Φ x₁ := by rw [← add_mul, hab, one_mul]
    linarith
