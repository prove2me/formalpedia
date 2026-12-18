-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_2_affine_carbon_poa_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:18:01.847084+00:00
-- url     : https://prove2.me/submissions/51961178-3bb2-4bf5-abda-4ba249aa0152

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (σ : ℝ) (hσ : 0 < σ) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then σ * x ⟨(), 0⟩ else 0
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let S : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip + σ * N.G1 g0 x
    (N.WE1 τ g0 σ).Nonempty ∧ (∀ x ∈ N.WE1 τ g0 σ, N.G1 g0 x = 0 ∧ S x = σ) ∧
      ∃ y ∈ N.feasible, S y = 3 / 4 * σ ∧ ∀ x ∈ N.WE1 τ g0 σ, S x = 4 / 3 * S y := by
  intro N τ g0 S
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
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = σ * x ⟨(), 0⟩ := fun x => v0 _ 0
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = 0 := fun x => v1 (σ * x ⟨(), 0⟩) 0
  have hg0 : g0 ⟨(), 0⟩ = 0 := v0 0 1
  have hg1 : g0 ⟨(), 1⟩ = 1 := v1 0 1
  have hpc : ∀ x : N.Flow,
      Inst.pricedCost τ (N.single g0) (fun _ => σ) x ⟨(), 0⟩ = σ * x ⟨(), 0⟩ ∧
      Inst.pricedCost τ (N.single g0) (fun _ => σ) x ⟨(), 1⟩ = σ := by
    intro x
    constructor
    · show τ x ⟨(), 0⟩ + ∑ _j : Unit, σ * g0 ⟨(), 0⟩ = σ * x ⟨(), 0⟩
      rw [Fintype.sum_unique, hτ0 x, hg0]; ring
    · show τ x ⟨(), 1⟩ + ∑ _j : Unit, σ * g0 ⟨(), 1⟩ = σ
      rw [Fintype.sum_unique, hτ1 x, hg1]; ring
  have hG : ∀ x : N.Flow, N.G1 g0 x = x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, g0 ip * x ip = _
    rw [hsum, hg0, hg1]; ring
  have hS : ∀ x : N.Flow, S x = σ * x ⟨(), 0⟩ * x ⟨(), 0⟩ + σ * x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, τ x ip * x ip + σ * N.G1 g0 x = _
    rw [hsum, hτ0 x, hτ1 x, hG]; ring
  have hwe : ∀ x ∈ N.WE1 τ g0 σ, x ⟨(), 0⟩ = 1 ∧ x ⟨(), 1⟩ = 0 := by
    intro x hx
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1⟩ := hpc x
    have hx1 : x ⟨(), 1⟩ = 0 := by
      by_contra hne
      have := hx.2 () 1 0 (lt_of_le_of_ne h1 (Ne.symm hne))
      change Inst.pricedCost τ (N.single g0) (fun _ => σ) x ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => σ) x ⟨(), 0⟩ at this
      rw [c0, c1] at this
      have : 1 ≤ x ⟨(), 0⟩ := by
        by_contra hlt; push_neg at hlt; nlinarith
      have hpos : 0 < x ⟨(), 1⟩ := lt_of_le_of_ne h1 (Ne.symm hne)
      linarith
    exact ⟨by linarith, hx1⟩
  let xw : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
  have hxw0 : xw ⟨(), 0⟩ = 1 := v0 1 0
  have hxw1 : xw ⟨(), 1⟩ = 0 := v1 1 0
  let yh : N.Flow := fun _ => 1 / 2
  have hyf : yh ∈ N.feasible := (hfeas yh).2 ⟨by norm_num, by norm_num, by norm_num⟩
  have hSy : S yh = 3 / 4 * σ := by
    rw [hS]; show σ * (1 / 2) * (1 / 2) + σ * (1 / 2) = 3 / 4 * σ; ring
  have hSx : ∀ x ∈ N.WE1 τ g0 σ, N.G1 g0 x = 0 ∧ S x = σ := by
    intro x hx
    obtain ⟨e0, e1⟩ := hwe x hx
    exact ⟨by rw [hG, e1], by rw [hS, e0, e1]; ring⟩
  refine ⟨⟨xw, (hfeas xw).2 ⟨by rw [hxw0]; norm_num, by rw [hxw1], by rw [hxw0, hxw1]; norm_num⟩,
    fun i p q hp => ?_⟩, hSx, yh, hyf, hSy, fun x hx => by rw [(hSx x hx).2, hSy]; ring⟩
  have hi : i = () := rfl
  subst hi
  obtain ⟨c0, c1⟩ := hpc xw
  change Inst.pricedCost τ (N.single g0) (fun _ => σ) xw ⟨(), p⟩ ≤
    Inst.pricedCost τ (N.single g0) (fun _ => σ) xw ⟨(), q⟩
  have hp' : p = 0 := by
    fin_cases p
    · rfl
    · exfalso; change 0 < xw ⟨(), 1⟩ at hp; rw [hxw1] at hp; exact lt_irrefl _ hp
  subst hp'
  fin_cases q
  · exact le_rfl
  · change Inst.pricedCost τ (N.single g0) (fun _ => σ) xw ⟨(), 0⟩ ≤
      Inst.pricedCost τ (N.single g0) (fun _ => σ) xw ⟨(), 1⟩
    rw [c0, c1, hxw0]; linarith
