-- Prove2me | solution 1 for CarbonPricingTraffic.example_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:44:33.868916+00:00
-- url     : https://prove2.me/submissions/1389f51e-2a70-47aa-90e9-d6f4476cfc09

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    let xz : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 2 else 0
    let yb : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 0 else 1
    (∀ t : ℝ, 1 / 2 < t → N.WE τ g (fun _ => t) = {xz} ∧ Inst.totalExt g () xz = 8) ∧
      (∀ t : ℝ, 0 < t → t < 1 / 6 → N.WE τ g (fun _ => t) = {yb} ∧ Inst.totalExt g () yb = 7) := by
  intro N xsv xwt τ g xz yb
  obtain ⟨f01, f02, f10, f12, f20, f21⟩ : ((0 : Fin 3) ≠ 1) ∧ ((0 : Fin 3) ≠ 2) ∧ ((1 : Fin 3) ≠ 0) ∧
      ((1 : Fin 3) ≠ 2) ∧ ((2 : Fin 3) ≠ 0) ∧ ((2 : Fin 3) ≠ 1) := by decide
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ + f ⟨(), 2⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_three (fun p => f ⟨default, p⟩)
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ ∨ ip = ⟨(), 2⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hext : ∀ x y : N.Flow, x ⟨(), 0⟩ = y ⟨(), 0⟩ → x ⟨(), 1⟩ = y ⟨(), 1⟩ →
      x ⟨(), 2⟩ = y ⟨(), 2⟩ → x = y := by
    intro x y h0 h1 h2
    funext ip
    rcases hall ip with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔ 0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧ 0 ≤ x ⟨(), 2⟩ ∧
      x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 2 := by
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
      · show ∑ p : Fin 3, x ⟨i, p⟩ = 2
        rw [Fin.sum_univ_three]; exact hs
  have c0 : ∀ t x, Inst.pricedCost τ g (fun _ => t) x ⟨(), 0⟩ = t * (xsv x + 5 / 2) := by
    intro t x; simp [Inst.pricedCost, τ, g, f01, f02, f10, f12, f20, f21]
  have c1 : ∀ t x, Inst.pricedCost τ g (fun _ => t) x ⟨(), 1⟩ = t * (5 / 2 + xwt x) := by
    intro t x; simp [Inst.pricedCost, τ, g, f01, f02, f10, f12, f20, f21]
  have c2 : ∀ t x, Inst.pricedCost τ g (fun _ => t) x ⟨(), 2⟩ = 1 / 4 + t * (xsv x + xwt x) := by
    intro t x; simp [Inst.pricedCost, τ, g, f01, f02, f10, f12, f20, f21]
  have hcases : ∀ (P : N.Path → Prop), P ⟨(), 0⟩ → P ⟨(), 1⟩ → P ⟨(), 2⟩ → ∀ ip, P ip := by
    intro P h0 h1 h2 ip
    rcases hall ip with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  -- Wardrop condition in terms of the three explicit costs
  have hWE : ∀ t x, x ∈ N.WE τ g (fun _ => t) ↔ x ∈ N.feasible ∧
      ∀ ip ip' : N.Path, 0 < x ip →
        Inst.pricedCost τ g (fun _ => t) x ip ≤ Inst.pricedCost τ g (fun _ => t) x ip' := by
    intro t x
    constructor
    · rintro ⟨hF, hw⟩
      refine ⟨hF, fun ⟨i, p⟩ ⟨i', p'⟩ hp => ?_⟩
      have hi : i = () := rfl
      have hi' : i' = () := rfl
      subst hi hi'
      exact hw () p p' hp
    · rintro ⟨hF, hw⟩
      exact ⟨hF, fun i p q hp => hw ⟨i, p⟩ ⟨i, q⟩ hp⟩
  have hxsv : ∀ x : N.Flow, xsv x = x ⟨(), 0⟩ + x ⟨(), 2⟩ := fun _ => rfl
  have hxwt : ∀ x : N.Flow, xwt x = x ⟨(), 1⟩ + x ⟨(), 2⟩ := fun _ => rfl
  have hG : ∀ x : N.Flow, Inst.totalExt g () x =
      (xsv x + 5 / 2) * x ⟨(), 0⟩ + (5 / 2 + xwt x) * x ⟨(), 1⟩ + (xsv x + xwt x) * x ⟨(), 2⟩ := by
    intro x
    simp only [Inst.totalExt]
    rw [hsum]; simp [g, f01, f02, f10, f12, f20, f21]
  refine ⟨fun t ht => ⟨?_, ?_⟩, fun t ht0 ht => ⟨?_, ?_⟩⟩
  · ext x
    simp only [Set.mem_singleton_iff]
    rw [hWE]
    constructor
    · rintro ⟨hF, hw⟩
      obtain ⟨h0, h1, h2, hs⟩ := (hfeas x).1 hF
      have e0 : x ⟨(), 0⟩ = 0 := by
        by_contra hne
        have hp : 0 < x ⟨(), 0⟩ := lt_of_le_of_ne h0 (Ne.symm hne)
        have := hw ⟨(), 0⟩ ⟨(), 2⟩ hp
        rw [c0, c2, hxsv, hxwt] at this
        nlinarith
      have e1 : x ⟨(), 1⟩ = 0 := by
        by_contra hne
        have hp : 0 < x ⟨(), 1⟩ := lt_of_le_of_ne h1 (Ne.symm hne)
        have := hw ⟨(), 1⟩ ⟨(), 2⟩ hp
        rw [c1, c2, hxsv, hxwt] at this
        nlinarith
      exact hext _ _ (by rw [e0]; rfl) (by rw [e1]; rfl) (by show _ = (2 : ℝ); linarith)
    · rintro rfl
      refine ⟨(hfeas _).2 ⟨by simp [xz, f01, f02, f10, f12, f20, f21], by simp [xz, f01, f02, f10, f12, f20, f21], by simp [xz, f01, f02, f10, f12, f20, f21], by simp [xz, f01, f02, f10, f12, f20, f21]⟩, ?_⟩
      refine hcases _ ?_ ?_ ?_
      · intro ip' h; simp [xz, f01, f02, f10, f12, f20, f21] at h
      · intro ip' h; simp [xz, f01, f02, f10, f12, f20, f21] at h
      · intro ip' _
        refine hcases (fun ip' => Inst.pricedCost τ g (fun _ => t) xz ⟨(), 2⟩ ≤
          Inst.pricedCost τ g (fun _ => t) xz ip') ?_ ?_ le_rfl ip'
        · rw [c0, c2, hxsv, hxwt]; simp [xz, f01, f02, f10, f12, f20, f21]; linarith
        · rw [c1, c2, hxsv, hxwt]; simp [xz, f01, f02, f10, f12, f20, f21]; linarith
  · rw [hG, hxsv, hxwt]; simp [xz, f01, f02, f10, f12, f20, f21]; norm_num
  · ext x
    simp only [Set.mem_singleton_iff]
    rw [hWE]
    constructor
    · rintro ⟨hF, hw⟩
      obtain ⟨h0, h1, h2, hs⟩ := (hfeas x).1 hF
      have e2 : x ⟨(), 2⟩ = 0 := by
        by_contra hne
        have hp : 0 < x ⟨(), 2⟩ := lt_of_le_of_ne h2 (Ne.symm hne)
        have a := hw ⟨(), 2⟩ ⟨(), 0⟩ hp
        have b := hw ⟨(), 2⟩ ⟨(), 1⟩ hp
        rw [c0, c2, hxsv, hxwt] at a
        rw [c1, c2, hxsv, hxwt] at b
        nlinarith
      have e01 : x ⟨(), 0⟩ = x ⟨(), 1⟩ := by
        rcases lt_trichotomy (x ⟨(), 0⟩) (x ⟨(), 1⟩) with hlt | heq | hgt
        · have hp : 0 < x ⟨(), 1⟩ := lt_of_le_of_lt h0 hlt
          have := hw ⟨(), 1⟩ ⟨(), 0⟩ hp
          rw [c0, c1, hxsv, hxwt, e2] at this
          nlinarith
        · exact heq
        · have hp : 0 < x ⟨(), 0⟩ := lt_of_le_of_lt h1 hgt
          have := hw ⟨(), 0⟩ ⟨(), 1⟩ hp
          rw [c0, c1, hxsv, hxwt, e2] at this
          nlinarith
      exact hext _ _ (by show _ = (1 : ℝ); linarith) (by show _ = (1 : ℝ); linarith)
        (by rw [e2]; rfl)
    · rintro rfl
      refine ⟨(hfeas _).2 ⟨by simp [yb, f01, f02, f10, f12, f20, f21], by simp [yb, f01, f02, f10, f12, f20, f21], by simp [yb, f01, f02, f10, f12, f20, f21], by simp [yb, f01, f02, f10, f12, f20, f21]; norm_num⟩, ?_⟩
      have k0 : Inst.pricedCost τ g (fun _ => t) yb ⟨(), 0⟩ = 7 / 2 * t := by
        rw [c0, hxsv]; simp [yb, f01, f02, f10, f12, f20, f21]; ring
      have k1 : Inst.pricedCost τ g (fun _ => t) yb ⟨(), 1⟩ = 7 / 2 * t := by
        rw [c1, hxwt]; simp [yb, f01, f02, f10, f12, f20, f21]; ring
      have k2 : Inst.pricedCost τ g (fun _ => t) yb ⟨(), 2⟩ = 1 / 4 + 2 * t := by
        rw [c2, hxsv, hxwt]; simp [yb, f01, f02, f10, f12, f20, f21]; ring
      refine hcases _ ?_ ?_ ?_
      · intro ip' _
        refine hcases (fun ip' => Inst.pricedCost τ g (fun _ => t) yb ⟨(), 0⟩ ≤
          Inst.pricedCost τ g (fun _ => t) yb ip') ?_ ?_ ?_ ip'
        · exact le_rfl
        · rw [k0, k1]
        · rw [k0, k2]; linarith
      · intro ip' _
        refine hcases (fun ip' => Inst.pricedCost τ g (fun _ => t) yb ⟨(), 1⟩ ≤
          Inst.pricedCost τ g (fun _ => t) yb ip') ?_ ?_ ?_ ip'
        · rw [k0, k1]
        · exact le_rfl
        · rw [k1, k2]; linarith
      · intro ip' h; simp [yb, f01, f02, f10, f12, f20, f21] at h
  · rw [hG, hxsv, hxwt]; simp [yb, f01, f02, f10, f12, f20, f21]; norm_num
