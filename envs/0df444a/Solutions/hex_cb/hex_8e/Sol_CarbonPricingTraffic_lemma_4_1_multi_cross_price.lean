-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_multi_cross_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:49:27.964722+00:00
-- url     : https://prove2.me/submissions/0fc524b7-9a6b-4082-8b47-3a8110caec6c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 0 then 0 else
      if (ip.2 : Fin 3) = 1 then 1 else 3
    let g : Fin 2 → N.Flow → N.Flow :=
      Inst.constExt (fun j (ip : N.Path) => if (ip.2 : Fin 3).val = j.val then 1 else 0)
    (∀ x ∈ N.WE τ g (fun _ => 0), Inst.totalExt g 1 x = 0) ∧
      (∀ x ∈ N.WE τ g (fun j => if j = 0 then 2 else 0), Inst.totalExt g 1 x = 1) ∧
      (N.WE τ g (fun _ => 0)).Nonempty ∧ (N.WE τ g (fun j => if j = 0 then 2 else 0)).Nonempty := by
  intro N τ g
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ ∨ ip = ⟨(), 2⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ + f ⟨(), 2⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_three (fun p => f ⟨default, p⟩)
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔ 0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧ 0 ≤ x ⟨(), 2⟩ ∧
      x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 1 := by
    intro x
    constructor
    · rintro ⟨h0, hd⟩
      refine ⟨h0 _, h0 _, h0 _, ?_⟩
      have := hd ()
      rw [Fin.sum_univ_three] at this
      exact this
    · rintro ⟨h0, h1, h2, hs⟩
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · rcases hall ip with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2
      · show ∑ p : Fin 3, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_three]; exact hs
  have hG1 : ∀ x : N.Flow, Inst.totalExt g 1 x = x ⟨(), 1⟩ := by
    intro x
    simp only [Inst.totalExt, g, Inst.constExt]
    rw [hsum]; simp
  have hτv : ∀ x : N.Flow, τ x ⟨(), 0⟩ = 0 ∧ τ x ⟨(), 1⟩ = 1 ∧ τ x ⟨(), 2⟩ = 3 := by
    intro x
    refine ⟨?_, ?_, ?_⟩
    · show (if (0 : Fin 3) = 0 then (0:ℝ) else if (0 : Fin 3) = 1 then 1 else 3) = 0
      simp +decide
    · show (if (1 : Fin 3) = 0 then (0:ℝ) else if (1 : Fin 3) = 1 then 1 else 3) = 1
      simp +decide
    · show (if (2 : Fin 3) = 0 then (0:ℝ) else if (2 : Fin 3) = 1 then 1 else 3) = 3
      simp +decide
  have hgv : ∀ x : N.Flow, g 0 x ⟨(), 0⟩ = 1 ∧ g 1 x ⟨(), 0⟩ = 0 ∧ g 0 x ⟨(), 1⟩ = 0 ∧
      g 1 x ⟨(), 1⟩ = 1 ∧ g 0 x ⟨(), 2⟩ = 0 ∧ g 1 x ⟨(), 2⟩ = 0 := by
    intro x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (if ((0 : Fin 3) : ℕ) = ((0 : Fin 2) : ℕ) then (1:ℝ) else 0) = 1
      simp +decide
    · show (if ((0 : Fin 3) : ℕ) = ((1 : Fin 2) : ℕ) then (1:ℝ) else 0) = 0
      simp +decide
    · show (if ((1 : Fin 3) : ℕ) = ((0 : Fin 2) : ℕ) then (1:ℝ) else 0) = 0
      simp +decide
    · show (if ((1 : Fin 3) : ℕ) = ((1 : Fin 2) : ℕ) then (1:ℝ) else 0) = 1
      simp +decide
    · show (if ((2 : Fin 3) : ℕ) = ((0 : Fin 2) : ℕ) then (1:ℝ) else 0) = 0
      simp +decide
    · show (if ((2 : Fin 3) : ℕ) = ((1 : Fin 2) : ℕ) then (1:ℝ) else 0) = 0
      simp +decide
  have hc : ∀ (p : Fin 2 → ℝ) (x : N.Flow),
      Inst.pricedCost τ g p x ⟨(), 0⟩ = p 0 ∧ Inst.pricedCost τ g p x ⟨(), 1⟩ = 1 + p 1 ∧
      Inst.pricedCost τ g p x ⟨(), 2⟩ = 3 := by
    intro p x
    obtain ⟨t0, t1, t2⟩ := hτv x
    obtain ⟨g00, g10, g01, g11, g02, g12⟩ := hgv x
    simp only [Inst.pricedCost, Fin.sum_univ_two, t0, t1, t2, g00, g10, g01, g11, g02, g12]
    refine ⟨by ring, by ring, by ring⟩
  -- price (0,0): only e₁ is used
  have hA : ∀ x ∈ N.WE τ g (fun _ => 0), x ⟨(), 1⟩ = 0 := by
    intro x hx
    obtain ⟨h0, h1, h2, hs⟩ := (hfeas x).1 hx.1
    by_contra hne
    have hpos : 0 < x ⟨(), 1⟩ := lt_of_le_of_ne h1 (Ne.symm hne)
    have := hx.2 () 1 0 hpos
    obtain ⟨c0, c1, -⟩ := hc (fun _ => 0) x
    change Inst.pricedCost τ g (fun _ => 0) x ⟨(), 1⟩ ≤ Inst.pricedCost τ g (fun _ => 0) x ⟨(), 0⟩
      at this
    rw [c0, c1] at this
    norm_num at this
  -- price (2,0): only e₂ is used
  have hB : ∀ x ∈ N.WE τ g (fun j => if j = 0 then 2 else 0), x ⟨(), 1⟩ = 1 := by
    intro x hx
    obtain ⟨h0, h1, h2, hs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1, c2⟩ := hc (fun j => if j = 0 then 2 else 0) x
    have hx0 : x ⟨(), 0⟩ = 0 := by
      by_contra hne
      have := hx.2 () 0 1 (lt_of_le_of_ne h0 (Ne.symm hne))
      change Inst.pricedCost τ g _ x ⟨(), 0⟩ ≤ Inst.pricedCost τ g _ x ⟨(), 1⟩ at this
      rw [c0, c1] at this
      norm_num at this
    have hx2 : x ⟨(), 2⟩ = 0 := by
      by_contra hne
      have := hx.2 () 2 1 (lt_of_le_of_ne h2 (Ne.symm hne))
      change Inst.pricedCost τ g _ x ⟨(), 2⟩ ≤ Inst.pricedCost τ g _ x ⟨(), 1⟩ at this
      rw [c2, c1] at this
      norm_num at this
    linarith
  let e : Fin 3 → N.Flow := fun r ip => if (ip.2 : Fin 3) = r then 1 else 0
  have hev : e 0 ⟨(), 0⟩ = 1 ∧ e 0 ⟨(), 1⟩ = 0 ∧ e 0 ⟨(), 2⟩ = 0 ∧
      e 1 ⟨(), 0⟩ = 0 ∧ e 1 ⟨(), 1⟩ = 1 ∧ e 1 ⟨(), 2⟩ = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (if (0 : Fin 3) = 0 then (1:ℝ) else 0) = 1
      simp +decide
    · show (if (1 : Fin 3) = 0 then (1:ℝ) else 0) = 0
      simp +decide
    · show (if (2 : Fin 3) = 0 then (1:ℝ) else 0) = 0
      simp +decide
    · show (if (0 : Fin 3) = 1 then (1:ℝ) else 0) = 0
      simp +decide
    · show (if (1 : Fin 3) = 1 then (1:ℝ) else 0) = 1
      simp +decide
    · show (if (2 : Fin 3) = 1 then (1:ℝ) else 0) = 0
      simp +decide
  obtain ⟨e00, e01, e02, e10, e11, e12⟩ := hev
  have he0 : e 0 ∈ N.feasible := (hfeas _).2 ⟨by rw [e00]; norm_num, by rw [e01], by rw [e02],
    by rw [e00, e01, e02]; norm_num⟩
  have he1 : e 1 ∈ N.feasible := (hfeas _).2 ⟨by rw [e10], by rw [e11]; norm_num, by rw [e12],
    by rw [e10, e11, e12]; norm_num⟩
  refine ⟨fun x hx => by rw [hG1]; exact hA x hx, fun x hx => by rw [hG1]; exact hB x hx,
    ⟨e 0, he0, fun i p q hp => ?_⟩, ⟨e 1, he1, fun i p q hp => ?_⟩⟩
  · obtain ⟨c0, c1, c2⟩ := hc (fun _ => 0) (e 0)
    have hp' : (⟨i, p⟩ : N.Path) = ⟨(), 0⟩ := by
      rcases hall ⟨i, p⟩ with h | h | h
      · exact h
      · rw [h, e01] at hp; exact absurd hp (lt_irrefl 0)
      · rw [h, e02] at hp; exact absurd hp (lt_irrefl 0)
    change Inst.pricedCost τ g _ (e 0) ⟨i, p⟩ ≤ Inst.pricedCost τ g _ (e 0) ⟨i, q⟩
    rw [hp']
    rcases hall ⟨i, q⟩ with h | h | h <;> rw [h] <;> simp only [c0, c1, c2] <;> norm_num
  · obtain ⟨c0, c1, c2⟩ := hc (fun j => if j = 0 then 2 else 0) (e 1)
    have hp' : (⟨i, p⟩ : N.Path) = ⟨(), 1⟩ := by
      rcases hall ⟨i, p⟩ with h | h | h
      · rw [h, e10] at hp; exact absurd hp (lt_irrefl 0)
      · exact h
      · rw [h, e12] at hp; exact absurd hp (lt_irrefl 0)
    change Inst.pricedCost τ g _ (e 1) ⟨i, p⟩ ≤ Inst.pricedCost τ g _ (e 1) ⟨i, q⟩
    rw [hp']
    rcases hall ⟨i, q⟩ with h | h | h <;> rw [h] <;> simp only [c0, c1, c2] <;> norm_num
