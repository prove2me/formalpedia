-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_2_fstar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:29:58.923687+00:00
-- url     : https://prove2.me/submissions/5fbe2cb7-f044-41ff-96c6-cadd3f603c08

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
theorem solution (N : Inst) {J : Type} [Fintype J] (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : N.BudgetFeasible (Inst.constExt g0) B) :
    {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x}.Nonempty ∧
    IsCompact {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x} ∧
    Convex ℝ {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x} ∧
    ∀ c : N.Flow, ∃ x ∈ {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x},
      ∀ y ∈ {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x},
        ∑ ip, c ip * x ip ≤ ∑ ip, c ip * y ip := by
  have hG : ∀ j (x : N.Flow), Inst.totalExt (Inst.constExt g0) j x = ∑ ip, g0 j ip * x ip :=
    fun j x => rfl
  set K := {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x} with hK
  have hne : K.Nonempty := by
    obtain ⟨-, x1, hx1, hx1B⟩ := hB
    exact ⟨x1, hx1, hx1B⟩
  have hRc : IsClosed {x : N.Flow | N.Respects (Inst.constExt g0) B x} := by
    have e : {x : N.Flow | N.Respects (Inst.constExt g0) B x}
        = ⋂ j, {x : N.Flow | ∑ ip, g0 j ip * x ip ≤ B j} := by
      ext x; simp [Inst.Respects, hG]
    rw [e]
    exact isClosed_iInter fun j => isClosed_le
      (continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip))
      continuous_const
  have hKc : IsCompact K :=
    (CarbonPricingTraffic.Aux.feasible_compact N).of_isClosed_subset
      ((CarbonPricingTraffic.Aux.feasible_closed N).inter hRc) fun x hx => hx.1
  have hKconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    refine ⟨CarbonPricingTraffic.Aux.feasible_convex N hx.1 hy.1 ha hb hab, fun j => ?_⟩
    have h1 := hx.2 j
    have h2 := hy.2 j
    rw [hG] at h1 h2 ⊢
    have e : ∑ ip, g0 j ip * (a • x + b • y) ip
        = a * ∑ ip, g0 j ip * x ip + b * ∑ ip, g0 j ip * y ip := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ip _ => by ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h1 ha
    have h4 := mul_le_mul_of_nonneg_left h2 hb
    have h5 : a * B j + b * B j = B j := by rw [← add_mul, hab, one_mul]
    linarith
  refine ⟨hne, hKc, hKconv, fun c => ?_⟩
  have hcont : ContinuousOn (fun x : N.Flow => ∑ ip, c ip * x ip) K :=
    (continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)).continuousOn
  obtain ⟨x0, hx0, hmin⟩ := hKc.exists_isMinOn hne hcont
  exact ⟨x0, hx0, fun y hy => hmin hy⟩
