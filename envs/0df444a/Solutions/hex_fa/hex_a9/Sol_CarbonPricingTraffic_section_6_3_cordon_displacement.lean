-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_3_cordon_displacement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:59:02.06749+00:00
-- url     : https://prove2.me/submissions/0eea8495-8f9d-47e3-a7fc-98dc7642eb28

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let cord : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let em : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 2
    (∀ t, 0 ≤ t → t < 1 → ∀ x ∈ N.WE1 τ cord t,
      N.G1 cord x = 1 ∧ N.G1 em x = 1 ∧ ∑ ip, τ x ip * x ip = 0) ∧
    (∀ t, 1 < t → ∀ x ∈ N.WE1 τ cord t,
      N.G1 cord x = 0 ∧ N.G1 em x = 2 ∧ ∑ ip, τ x ip * x ip = 1) ∧
    ∀ t, 0 ≤ t → (N.WE1 τ cord t).Nonempty := by
  intro N τ cord em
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
  have v0 : ∀ (a b : ℝ), (if (0 : Fin 2) = 0 then a else b) = a := fun a b => by simp
  have v1 : ∀ (a b : ℝ), (if (1 : Fin 2) = 0 then a else b) = b := fun a b => by simp +decide
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = 0 := fun x => v0 0 1
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = 1 := fun x => v1 0 1
  have hc0 : cord ⟨(), 0⟩ = 1 := v0 1 0
  have hc1 : cord ⟨(), 1⟩ = 0 := v1 1 0
  have he0 : em ⟨(), 0⟩ = 1 := v0 1 2
  have he1 : em ⟨(), 1⟩ = 2 := v1 1 2
  have hpc : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ (N.single cord) (fun _ => t) x ⟨(), 0⟩ = t ∧
      Inst.pricedCost τ (N.single cord) (fun _ => t) x ⟨(), 1⟩ = 1 := by
    intro t x
    constructor
    · show τ x ⟨(), 0⟩ + ∑ _j : Unit, t * cord ⟨(), 0⟩ = t
      rw [Fintype.sum_unique, hτ0 x, hc0]; ring
    · show τ x ⟨(), 1⟩ + ∑ _j : Unit, t * cord ⟨(), 1⟩ = 1
      rw [Fintype.sum_unique, hτ1 x, hc1]; ring
  have hG : ∀ (g : N.Path → ℝ) (x : N.Flow), N.G1 g x = g ⟨(), 0⟩ * x ⟨(), 0⟩ + g ⟨(), 1⟩ * x ⟨(), 1⟩ :=
    fun g x => hsum _
  have hT : ∀ x : N.Flow, ∑ ip, τ x ip * x ip = x ⟨(), 1⟩ := by
    intro x; rw [hsum, hτ0 x, hτ1 x]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro t ht0 ht1 x hx
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1⟩ := hpc t x
    have hx1 : x ⟨(), 1⟩ = 0 := by
      by_contra hne
      have := hx.2 () 1 0 (lt_of_le_of_ne h1 (Ne.symm hne))
      change Inst.pricedCost τ (N.single cord) (fun _ => t) x ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single cord) (fun _ => t) x ⟨(), 0⟩ at this
      rw [c0, c1] at this
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hG, hc0, hc1]; linarith
    · rw [hG, he0, he1]; linarith
    · rw [hT, hx1]
  · intro t ht x hx
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1⟩ := hpc t x
    have hx0 : x ⟨(), 0⟩ = 0 := by
      by_contra hne
      have := hx.2 () 0 1 (lt_of_le_of_ne h0 (Ne.symm hne))
      change Inst.pricedCost τ (N.single cord) (fun _ => t) x ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single cord) (fun _ => t) x ⟨(), 1⟩ at this
      rw [c0, c1] at this
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hG, hc0, hc1]; linarith
    · rw [hG, he0, he1]; linarith
    · rw [hT]; linarith
  · intro t ht
    let e : Fin 2 → N.Flow := fun r ip => if (ip.2 : Fin 2) = r then 1 else 0
    have e00 : e 0 ⟨(), 0⟩ = 1 := v0 1 0
    have e01 : e 0 ⟨(), 1⟩ = 0 := v1 1 0
    have e10 : e 1 ⟨(), 0⟩ = 0 := by
      show (if (0 : Fin 2) = 1 then (1:ℝ) else 0) = 0
      simp +decide
    have e11 : e 1 ⟨(), 1⟩ = 1 := by
      show (if (1 : Fin 2) = 1 then (1:ℝ) else 0) = 1
      simp
    by_cases hle : t ≤ 1
    · refine ⟨e 0, (hfeas _).2 ⟨by rw [e00]; norm_num, by rw [e01], by rw [e00, e01]; norm_num⟩,
        fun i p q hp => ?_⟩
      obtain ⟨c0, c1⟩ := hpc t (e 0)
      have hp' : (⟨i, p⟩ : N.Path) = ⟨(), 0⟩ := by
        rcases hall ⟨i, p⟩ with h | h
        · exact h
        · rw [h, e01] at hp; exact absurd hp (lt_irrefl 0)
      change Inst.pricedCost τ (N.single cord) _ (e 0) ⟨i, p⟩ ≤
        Inst.pricedCost τ (N.single cord) _ (e 0) ⟨i, q⟩
      rw [hp']
      rcases hall ⟨i, q⟩ with h | h <;> rw [h] <;> simp only [c0, c1] <;> linarith
    · push Not at hle
      refine ⟨e 1, (hfeas _).2 ⟨by rw [e10], by rw [e11]; norm_num, by rw [e10, e11]; norm_num⟩,
        fun i p q hp => ?_⟩
      obtain ⟨c0, c1⟩ := hpc t (e 1)
      have hp' : (⟨i, p⟩ : N.Path) = ⟨(), 1⟩ := by
        rcases hall ⟨i, p⟩ with h | h
        · rw [h, e10] at hp; exact absurd hp (lt_irrefl 0)
        · exact h
      change Inst.pricedCost τ (N.single cord) _ (e 1) ⟨i, p⟩ ≤
        Inst.pricedCost τ (N.single cord) _ (e 1) ⟨i, q⟩
      rw [hp']
      rcases hall ⟨i, q⟩ with h | h <;> rw [h] <;> simp only [c0, c1] <;> linarith
