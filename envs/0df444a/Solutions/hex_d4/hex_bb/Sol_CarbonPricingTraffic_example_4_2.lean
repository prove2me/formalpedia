-- Prove2me | solution 1 for CarbonPricingTraffic.example_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:46:27.21777+00:00
-- url     : https://prove2.me/submissions/7d8cdf82-cbd5-4be4-b8cf-4c213ffc68a6

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (D : ℝ) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => D, d_pos := fun _ => hD }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    N.WE1 τ g0 1 = N.feasible ∧ N.G1 g0 '' N.WE1 τ g0 1 = Set.Icc 0 D := by
  intro N τ g0
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_two (fun p => f ⟨default, p⟩)
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; rfl
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔
      0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧ x ⟨(), 0⟩ + x ⟨(), 1⟩ = D := by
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
      · show ∑ p : Fin 2, x ⟨i, p⟩ = D
        rw [Fin.sum_univ_two]; exact hs
  have hc : ∀ (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => 1) x ip = 1 := by
    intro x ip
    simp only [Inst.pricedCost, Inst.single, Fintype.univ_unit, Finset.sum_singleton, τ, g0]
    rcases hall ip with rfl | rfl <;> norm_num
  have hWE : N.WE1 τ g0 1 = N.feasible := by
    ext x
    constructor
    · exact fun h => h.1
    · intro hx
      exact ⟨hx, fun i p q _ => by rw [hc, hc]⟩
  refine ⟨hWE, ?_⟩
  rw [hWE]
  ext r
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx
    have hG : N.G1 g0 x = x ⟨(), 1⟩ := by
      simp only [Inst.G1]; rw [hsum]; simp [g0]
    rw [hG]; constructor <;> linarith
  · rintro ⟨hr0, hrD⟩
    let x : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then D - r else r
    refine ⟨x, (hfeas x).2 ⟨by simp [x]; linarith, by simp [x]; linarith, by simp [x]⟩, ?_⟩
    simp only [Inst.G1]; rw [hsum]; simp [g0, x]
