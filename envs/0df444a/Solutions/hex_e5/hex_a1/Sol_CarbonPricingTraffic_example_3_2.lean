-- Prove2me | solution 1 for CarbonPricingTraffic.example_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:41:14.819215+00:00
-- url     : https://prove2.me/submissions/d61dafdb-b8b2-4ea6-bfd0-573043d3a45b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ _ => 0
    let g : Fin 2 → N.Flow → N.Flow :=
      Inst.constExt (fun j (ip : N.Path) => if (ip.2 : Fin 2) = j then 1 else 0)
    N.ParetoMinimal g (fun _ => 1 / 2) ∧
      (∀ x ∈ N.feasible, N.Respects g (fun _ => 1 / 2) x → ∀ ip, x ip = 1 / 2) ∧
      (∀ price : Fin 2 → ℝ, (fun _ => 1 / 2) ∈ N.WE τ g price → price 0 = price 1) ∧
      ¬ N.StrictlyImplementable τ g (fun _ => 1 / 2) := by
  intro N τ g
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
      0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧ x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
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
  have hG : ∀ (x : N.Flow) (j : Fin 2), Inst.totalExt g j x = x ⟨(), j⟩ := by
    intro x j
    simp only [Inst.totalExt, g, Inst.constExt]
    rw [hsum]
    fin_cases j <;> simp
  have hc : ∀ (price : Fin 2 → ℝ) (x : N.Flow) (r : Fin 2),
      Inst.pricedCost τ g price x ⟨(), r⟩ = price r := by
    intro price x r
    simp only [Inst.pricedCost, τ, g, Inst.constExt, zero_add]
    rw [Fin.sum_univ_two]
    fin_cases r <;> simp
  have hresp : ∀ x ∈ N.feasible, N.Respects g (fun _ => 1 / 2) x → ∀ ip, x ip = 1 / 2 := by
    intro x hx hR ip
    obtain ⟨-, -, hs⟩ := (hfeas x).1 hx
    have h0 := hR 0
    have h1 := hR 1
    rw [hG] at h0 h1
    rcases hall ip with rfl | rfl
    · simp only at h0 h1 ⊢; linarith
    · simp only at h0 h1 ⊢; linarith
  have hstar : (fun _ => (1 : ℝ) / 2 : N.Flow) ∈ N.feasible :=
    (hfeas _).2 ⟨by norm_num, by norm_num, by norm_num⟩
  have hprice : ∀ price : Fin 2 → ℝ, (fun _ => 1 / 2) ∈ N.WE τ g price → price 0 = price 1 := by
    intro price hW
    have h01 := hW.2 () 0 1 (by norm_num)
    have h10 := hW.2 () 1 0 (by norm_num)
    rw [hc, hc] at h01 h10
    linarith
  refine ⟨⟨⟨fun _ => by norm_num, _, hstar, fun j => by rw [hG]⟩, ?_⟩, hresp, hprice, ?_⟩
  · rintro B' ⟨hB0, x, hx, hR⟩ hle
    obtain ⟨-, -, hs⟩ := (hfeas x).1 hx
    have h0 := hR 0
    have h1 := hR 1
    rw [hG] at h0 h1
    have l0 := hle 0
    have l1 := hle 1
    simp only at l0 l1
    have e0 : B' 0 = 1 / 2 := by linarith
    have e1 : B' 1 = 1 / 2 := by linarith
    funext j
    fin_cases j
    · exact e0
    · exact e1
  · rintro ⟨-, price, hp0, ⟨x, hxW, hxR⟩, hall'⟩
    have hx := hresp x hxW.1 hxR
    have hxe : x = fun _ => 1 / 2 := funext hx
    rw [hxe] at hxW
    have heq := hprice price hxW
    let y : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    have hyF : y ∈ N.feasible := (hfeas y).2 ⟨by simp [y], by simp [y], by simp [y]⟩
    have hyW : y ∈ N.WE τ g price := by
      refine ⟨hyF, fun i p q _ => ?_⟩
      have hi : i = () := rfl
      subst hi
      rw [hc, hc]
      fin_cases p <;> fin_cases q <;> simp [heq]
    have := hall' y hyW 0
    rw [hG] at this
    simp [y] at this
    norm_num at this
