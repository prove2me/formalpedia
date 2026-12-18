-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_monotonicity_necessary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:26:37.92506+00:00
-- url     : https://prove2.me/submissions/fa2dfa34-5a8c-4218-968f-d5e3008ae27c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then 2 * (1 - x ⟨(), 0⟩) else 1
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let x₁ : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let x₂ : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    Continuous τ ∧ x₁ ∈ N.WE1 τ g0 0 ∧ x₂ ∈ N.WE1 τ g0 (1 / 2) ∧
      N.G1 g0 x₁ = 0 ∧ N.G1 g0 x₂ = 1 ∧
      ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) = -2 := by
  intro N τ g0 x₁ x₂
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; rfl
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_two (fun p => f ⟨default, p⟩)
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔ 0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧
      x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
    intro x
    constructor
    · rintro ⟨h0, hd⟩
      refine ⟨h0 _, h0 _, ?_⟩
      have := hd ()
      rw [Fin.sum_univ_two] at this
      exact this
    · rintro ⟨h0, h1, hs⟩
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · rcases hall ip with rfl | rfl
        · exact h0
        · exact h1
      · show ∑ p : Fin 2, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_two]; exact hs
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = 2 * (1 - x ⟨(), 0⟩) := fun x => by
    show (if (0 : Fin 2) = 0 then 2 * (1 - x ⟨(), 0⟩) else 1) = _
    simp
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = 1 := fun x => by
    show (if (1 : Fin 2) = 0 then 2 * (1 - x ⟨(), 0⟩) else (1 : ℝ)) = 1
    simp
  have hg0 : g0 ⟨(), 0⟩ = 1 := by show (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1; simp
  have hg1 : g0 ⟨(), 1⟩ = 0 := by show (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0; simp
  have ha0 : x₁ ⟨(), 0⟩ = 0 := by show (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) = 0; simp
  have ha1 : x₁ ⟨(), 1⟩ = 1 := by show (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) = 1; simp
  have hb0 : x₂ ⟨(), 0⟩ = 1 := by show (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1; simp
  have hb1 : x₂ ⟨(), 1⟩ = 0 := by show (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0; simp
  have hc : ∀ (t : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => t) x ip = τ x ip + t * g0 ip := by
    intro t x ip
    simp [Inst.pricedCost, Inst.single]
  have hG : ∀ x : N.Flow, N.G1 g0 x = x ⟨(), 0⟩ := by
    intro x
    show ∑ ip, g0 ip * x ip = _
    rw [hsum, hg0, hg1]; ring
  have hf1 : x₁ ∈ N.feasible :=
    (hfeas x₁).2 ⟨by rw [ha0], by rw [ha1]; norm_num, by rw [ha0, ha1]; norm_num⟩
  have hf2 : x₂ ∈ N.feasible :=
    (hfeas x₂).2 ⟨by rw [hb0]; norm_num, by rw [hb1], by rw [hb0, hb1]; norm_num⟩
  refine ⟨?_, ⟨hf1, fun i p q hp => ?_⟩, ⟨hf2, fun i p q hp => ?_⟩, by rw [hG, ha0],
    by rw [hG, hb0], ?_⟩
  · refine continuous_pi fun ip => ?_
    rcases hall ip with rfl | rfl
    · have : (fun x : N.Flow => τ x ⟨(), 0⟩) = fun x => 2 * (1 - x ⟨(), 0⟩) := funext hτ0
      rw [this]; fun_prop
    · have : (fun x : N.Flow => τ x ⟨(), 1⟩) = fun _ => 1 := funext hτ1
      rw [this]; exact continuous_const
  · have hp' : (⟨i, p⟩ : N.Path) = ⟨(), 1⟩ := by
      rcases hall ⟨i, p⟩ with h | h
      · rw [h, ha0] at hp; exact absurd hp (lt_irrefl 0)
      · exact h
    change Inst.pricedCost τ _ _ x₁ ⟨i, p⟩ ≤ Inst.pricedCost τ _ _ x₁ ⟨i, q⟩
    rw [hp', hc, hc]
    rcases hall ⟨i, q⟩ with h | h <;> rw [h] <;>
      simp only [hτ0 x₁, hτ1 x₁, ha0, hg0, hg1] <;> norm_num
  · have hp' : (⟨i, p⟩ : N.Path) = ⟨(), 0⟩ := by
      rcases hall ⟨i, p⟩ with h | h
      · exact h
      · rw [h, hb1] at hp; exact absurd hp (lt_irrefl 0)
    change Inst.pricedCost τ _ _ x₂ ⟨i, p⟩ ≤ Inst.pricedCost τ _ _ x₂ ⟨i, q⟩
    rw [hp', hc, hc]
    rcases hall ⟨i, q⟩ with h | h <;> rw [h] <;>
      simp only [hτ0 x₂, hτ1 x₂, hb0, hg0, hg1] <;> norm_num
  · rw [hsum, hτ0, hτ0, hτ1, hτ1, ha0, ha1, hb0, hb1]; norm_num
