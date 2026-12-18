-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_4_D_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:29:31.987522+00:00
-- url     : https://prove2.me/submissions/e04406cd-3e36-4dbf-bfd5-4ea55dff431b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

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

end CarbonPricingTraffic.Aux

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (y : N.Flow) (hy : y ∈ N.feasible) :
    ∃ x₀ ∈ N.feasible, (∀ x ∈ N.feasible,
      ∑ ip, τ x ip * (y ip - x ip) ≤ ∑ ip, τ x₀ ip * (y ip - x₀ ip)) ∧
      0 ≤ ∑ ip, τ x₀ ip * (y ip - x₀ ip) := by
  have hcont : ContinuousOn (fun x : N.Flow => ∑ ip, τ x ip * (y ip - x ip)) N.feasible := by
    apply continuousOn_finset_sum
    intro ip _
    exact ((continuous_apply ip).comp_continuousOn hτ).mul
      (continuous_const.sub (continuous_apply ip)).continuousOn
  obtain ⟨x₀, hx₀, hmax⟩ := (CarbonPricingTraffic.Aux.feasible_compact N).exists_isMaxOn
    ⟨y, hy⟩ hcont
  refine ⟨x₀, hx₀, fun x hx => hmax hx, ?_⟩
  have := hmax hy
  simp only [Set.mem_ofPred_eq, sub_self, mul_zero, Finset.sum_const_zero] at this
  exact this
