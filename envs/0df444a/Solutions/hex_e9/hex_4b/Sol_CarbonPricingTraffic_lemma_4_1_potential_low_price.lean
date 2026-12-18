-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_potential_low_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:22:10.075624+00:00
-- url     : https://prove2.me/submissions/c5127336-53bf-485a-b8ed-49d8b1bf77bb

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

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

namespace CarbonPricingTraffic.C51

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le


/-- `Φ + t Ψ` is a convex potential of `τ + t g` for `t ≥ 0`. -/
theorem pot_add (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * Ψ x)
      (Inst.pricedCost τ (fun (_ : Unit) => g) (fun _ => t)) := by
  obtain ⟨⟨hdΦ, hgΦ⟩, hcΦ⟩ := hΦ
  obtain ⟨⟨hdΨ, hgΨ⟩, hcΨ⟩ := hΨ
  refine ⟨⟨hdΦ.add (hdΨ.const_mul t), fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * Ψ x)
        (fderivWithin ℝ Φ (Ici 0) x + t • fderivWithin ℝ Ψ (Ici 0) x) (Ici 0) x :=
      (hdΦ x hx0).hasFDerivWithinAt.add ((hdΨ x hx0).hasFDerivWithinAt.const_mul t)
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hgΦ x hx a, hgΨ x hx a, smul_eq_mul]
    simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton]
  · exact hcΦ.add (hcΨ.smul ht)

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
        Φ x ≤ sInf (Φ '' N.feasible) + C * t) ∧
      ∀ x : ℝ → N.Flow, (∀ t, 0 < t → x t ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t)) →
        Filter.Tendsto (fun t => Φ (x t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (sInf (Φ '' N.feasible))) := by
  have hK := CarbonPricingTraffic.Aux.feasible_compact N
  have hFne : N.feasible.Nonempty := CarbonPricingTraffic.Aux.feasible_nonempty N
  have hsub : N.feasible ⊆ Set.Ici (0 : N.Flow) := fun y hy => (fun ip => hy.1 ip : (0 : N.Flow) ≤ y)
  have hΦc : ContinuousOn Φ N.feasible := hΦ.1.1.continuousOn.mono hsub
  have hΨc : ContinuousOn Ψ N.feasible := hΨ.1.1.continuousOn.mono hsub
  obtain ⟨y0, hy0, hmin0⟩ := hK.exists_isMinOn hFne hΦc
  have hinf : sInf (Φ '' N.feasible) = Φ y0 :=
    IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hy0, by rintro _ ⟨z, hz, rfl⟩; exact hmin0 hz⟩
  obtain ⟨ylo, hylo, hminΨ⟩ := hK.exists_isMinOn hFne hΨc
  obtain ⟨yhi, hyhi, hmaxΨ⟩ := hK.exists_isMaxOn hFne hΨc
  set C := Ψ yhi - Ψ ylo with hC
  have hC0 : 0 ≤ C := by have := hmaxΨ hylo; simp only [Set.mem_setOf_eq] at this; linarith
  have bound : ∀ t, 0 < t → ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      Φ x ≤ sInf (Φ '' N.feasible) + C * t := by
    intro t ht x hx
    have h := ((proposition_4_1 N _ _ (pot_add N τ Φ hΦ g Ψ hΨ t ht.le)).1 x hx.1).1 hx y0 hy0
    have h1 : Ψ y0 ≤ Ψ yhi := hmaxΨ hy0
    have h2 : Ψ ylo ≤ Ψ x := hminΨ hx.1
    rw [hinf, hC]
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) ht.le]
  refine ⟨⟨C, hC0, bound⟩, fun x hx => ?_⟩
  have hup : Filter.Tendsto (fun t : ℝ => sInf (Φ '' N.feasible) + C * t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sInf (Φ '' N.feasible))) := by
    have : Filter.Tendsto (fun t : ℝ => sInf (Φ '' N.feasible) + C * t) (nhds 0)
        (nhds (sInf (Φ '' N.feasible) + C * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hinf]; exact hmin0 (hx t ht).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact bound t ht (x t) (hx t ht)
