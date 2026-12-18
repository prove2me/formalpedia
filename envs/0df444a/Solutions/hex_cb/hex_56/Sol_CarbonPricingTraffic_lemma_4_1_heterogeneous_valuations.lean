-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_heterogeneous_valuations
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:09:08.490745+00:00
-- url     : https://prove2.me/submissions/693c1a44-9885-4c09-865f-bb1305b6415a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then x ⟨(0 : Fin 2), (0 : Fin 2)⟩ + x ⟨(1 : Fin 2), (0 : Fin 2)⟩ else 1
    let e : N.Path → ℝ := fun ip =>
      if (ip.2 : Fin 2) = 0 then (if (ip.1 : Fin 2) = 0 then 1 else 3) else 0
    let α : Fin 2 → ℝ := fun i => if i = 0 then 1 else 1 / 10
    let g0 : N.Path → ℝ := fun ip => α ip.1 * e ip
    let x₁ : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 1 else 0)
      else (if (ip.2 : Fin 2) = 0 then 0 else 1)
    let x₂ : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 0 else 1)
      else (if (ip.2 : Fin 2) = 0 then 17 / 20 else 3 / 20)
    x₁ ∈ N.WE1 τ g0 0 ∧ x₂ ∈ N.WE1 τ g0 (1 / 2) ∧
      N.G1 g0 x₁ = 1 ∧ N.G1 g0 x₂ = 51 / 200 ∧ N.G1 e x₁ = 1 ∧ N.G1 e x₂ = 51 / 20 := by
  intro N τ e α g0 x₁ x₂
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip =
      f ⟨0, 0⟩ + f ⟨0, 1⟩ + (f ⟨1, 0⟩ + f ⟨1, 1⟩) := by
    intro f
    rw [Fintype.sum_sigma]
    show ∑ i : Fin 2, ∑ p : Fin 2, f ⟨i, p⟩ = _
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hfeas : ∀ u : N.Flow, (∀ ip, 0 ≤ u ip) → u ⟨0, 0⟩ + u ⟨0, 1⟩ = 1 →
      u ⟨1, 0⟩ + u ⟨1, 1⟩ = 1 → u ∈ N.feasible := by
    intro u h0 h1 h2
    refine ⟨h0, fun i => ?_⟩
    show ∑ p : Fin 2, u ⟨i, p⟩ = 1
    rw [Fin.sum_univ_two]
    fin_cases i
    · exact h1
    · exact h2
  have hc : ∀ (t : ℝ) (u : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => t) u ip = τ u ip + t * g0 ip := by
    intro t u ip
    simp [Inst.pricedCost, Inst.single]
  refine ⟨⟨hfeas _ ?_ ?_ ?_, ?_⟩, ⟨hfeas _ ?_ ?_ ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, p⟩; fin_cases i <;> fin_cases p <;> simp [x₁]
  · simp [x₁]
  · simp [x₁]
  · intro i p q hp
    rw [hc, hc]
    fin_cases i <;> fin_cases p <;> fin_cases q <;> simp_all [x₁, τ, g0, α, e] <;> norm_num
  · rintro ⟨i, p⟩; fin_cases i <;> fin_cases p <;> simp [x₂] <;> norm_num
  · simp [x₂]
  · simp [x₂]; norm_num
  · intro i p q hp
    rw [hc, hc]
    fin_cases i <;> fin_cases p <;> fin_cases q <;> simp_all [x₂, τ, g0, α, e] <;> norm_num
  · show ∑ ip, g0 ip * x₁ ip = 1
    rw [hsum]; simp [g0, α, e, x₁]
  · show ∑ ip, g0 ip * x₂ ip = 51 / 200
    rw [hsum]; simp [g0, α, e, x₂]; norm_num
  · show ∑ ip, e ip * x₁ ip = 1
    rw [hsum]; simp [e, x₁]
  · show ∑ ip, e ip * x₂ ip = 51 / 20
    rw [hsum]; simp [e, x₂]; norm_num
