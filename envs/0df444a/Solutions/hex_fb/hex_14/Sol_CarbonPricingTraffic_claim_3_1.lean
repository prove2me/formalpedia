-- Prove2me | solution 1 for CarbonPricingTraffic.claim_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:46:28.529475+00:00
-- url     : https://prove2.me/submissions/26402424-c0f8-4a28-98b9-9b343d1f602a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_87.hex_fb.Thm_CarbonPricingTraffic_theorem_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g0 : J → N.Path → ℝ) (hg0 : ∀ j ip, 0 ≤ g0 j ip) (B : J → ℝ)
    (hB : N.ParetoMinimal (Inst.constExt g0) B) (u : N.Flow) (hu : u ∈ N.feasible)
    (huB : N.Respects (Inst.constExt g0) B u) :
    N.FlowImplementable τ (Inst.constExt g0) u ↔
      u ∈ {x | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x ∧
        ∀ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y →
          ∑ ip, τ u ip * x ip ≤ ∑ ip, τ u ip * y ip} := by
  -- every flow respecting a Pareto-minimal budget exhausts it
  have hGu : ∀ j, Inst.totalExt (Inst.constExt g0) j u = B j := by
    have hnn : ∀ j, 0 ≤ Inst.totalExt (Inst.constExt g0) j u := fun j =>
      Finset.sum_nonneg fun ip _ => mul_nonneg (hg0 j ip) (hu.1 ip)
    have := hB.2 (fun j => Inst.totalExt (Inst.constExt g0) j u) ⟨hnn, u, hu, fun j => le_rfl⟩ huB
    exact fun j => congrFun this j
  rw [theorem_3_1 N τ (Inst.constExt g0) u hu]
  have hcon : ∀ x, (∀ j, ∑ ip, Inst.constExt g0 j u ip * x ip ≤
      Inst.totalExt (Inst.constExt g0) j u) ↔ N.Respects (Inst.constExt g0) B x := by
    intro x
    simp only [Inst.Respects, ← hGu]
    rfl
  constructor
  · rintro ⟨-, hopt⟩
    exact ⟨hu, huB, fun y hy hyB => hopt y hy ((hcon y).2 hyB)⟩
  · rintro ⟨-, -, hopt⟩
    exact ⟨hu, fun x hx hxc => hopt x hx ((hcon x).1 hxc)⟩
