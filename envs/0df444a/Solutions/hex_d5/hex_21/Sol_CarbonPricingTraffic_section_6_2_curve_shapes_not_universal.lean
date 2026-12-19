-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_2_curve_shapes_not_universal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:24:17.770474+00:00
-- url     : https://prove2.me/submissions/eef2a3e0-d90c-488e-aa4e-d1bed982b01b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then x ⟨(), 0⟩ else x ⟨(), 1⟩ + 2
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∀ t : ℝ, 0 ≤ t → (N.WE1 τ g0 t).Nonempty ∧ ∀ x ∈ N.WE1 τ g0 t,
      x ⟨(), 0⟩ = max 0 (min 1 ((3 - t) / 2))) ∧
    (∀ x ∈ N.WE1 τ g0 0, ∀ y ∈ N.WE1 τ g0 1, ∀ z ∈ N.WE1 τ g0 2,
      (N.G1 g0 x + N.G1 g0 z) / 2 < N.G1 g0 y) ∧
    (∀ x ∈ N.WE1 τ g0 1, ∀ y ∈ N.WE1 τ g0 2, ∀ z ∈ N.WE1 τ g0 3,
      T y < (T x + T z) / 2) := by
  intro N τ g0 T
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
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = x ⟨(), 0⟩ := fun x => v0 _ _
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = x ⟨(), 1⟩ + 2 := fun x => v1 (x ⟨(), 0⟩) _
  have hg0 : g0 ⟨(), 0⟩ = 1 := v0 1 0
  have hg1 : g0 ⟨(), 1⟩ = 0 := v1 1 0
  have hpc : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 0⟩ = x ⟨(), 0⟩ + t ∧
      Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 1⟩ = x ⟨(), 1⟩ + 2 := by
    intro t x
    constructor
    · show τ x ⟨(), 0⟩ + ∑ _j : Unit, t * g0 ⟨(), 0⟩ = _
      rw [Fintype.sum_unique, hτ0 x, hg0]; ring
    · show τ x ⟨(), 1⟩ + ∑ _j : Unit, t * g0 ⟨(), 1⟩ = _
      rw [Fintype.sum_unique, hτ1 x, hg1]; ring
  have hG : ∀ x : N.Flow, N.G1 g0 x = x ⟨(), 0⟩ := by
    intro x
    show ∑ ip, g0 ip * x ip = _
    rw [hsum, hg0, hg1]; ring
  have hT : ∀ x : N.Flow, T x = x ⟨(), 0⟩ * x ⟨(), 0⟩ + (x ⟨(), 1⟩ + 2) * x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, τ x ip * x ip = _
    rw [hsum, hτ0 x, hτ1 x]
  -- the target value m(t) and its characterizing properties
  have hm : ∀ t : ℝ, 0 ≤ max 0 (min 1 ((3 - t) / 2)) ∧ max 0 (min 1 ((3 - t) / 2)) ≤ 1 ∧
      (0 < max 0 (min 1 ((3 - t) / 2)) → 2 * max 0 (min 1 ((3 - t) / 2)) ≤ 3 - t) ∧
      (max 0 (min 1 ((3 - t) / 2)) < 1 → 3 - t ≤ 2 * max 0 (min 1 ((3 - t) / 2))) := by
    intro t
    rcases le_total ((3 - t) / 2) 1 with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total 0 ((3 - t) / 2) with h2 | h2
      · rw [max_eq_right h2]
        refine ⟨h2, h1, fun _ => by linarith, fun _ => by linarith⟩
      · rw [max_eq_left h2]
        refine ⟨le_rfl, zero_le_one, fun h => absurd h (lt_irrefl 0), fun _ => by linarith⟩
    · rw [min_eq_left h1, max_eq_right zero_le_one]
      refine ⟨zero_le_one, le_rfl, fun _ => by linarith, fun h => absurd h (lt_irrefl 1)⟩
  have hwe : ∀ t : ℝ, ∀ x ∈ N.WE1 τ g0 t, x ⟨(), 0⟩ = max 0 (min 1 ((3 - t) / 2)) := by
    intro t x hx
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1⟩ := hpc t x
    have A : 0 < x ⟨(), 0⟩ → x ⟨(), 0⟩ + t ≤ x ⟨(), 1⟩ + 2 := by
      intro hp
      have := hx.2 () 0 1 hp
      change Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 1⟩ at this
      rw [c0, c1] at this; exact this
    have B : 0 < x ⟨(), 1⟩ → x ⟨(), 1⟩ + 2 ≤ x ⟨(), 0⟩ + t := by
      intro hp
      have := hx.2 () 1 0 hp
      change Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 0⟩ at this
      rw [c0, c1] at this; exact this
    rcases h0.lt_or_eq with hp0 | hp0
    · rcases h1.lt_or_eq with hp1 | hp1
      · have e : x ⟨(), 0⟩ = (3 - t) / 2 := by linarith [A hp0, B hp1]
        have a1 : (3 - t) / 2 ≤ 1 := by linarith
        have a2 : 0 ≤ (3 - t) / 2 := by linarith
        rw [min_eq_right a1, max_eq_right a2, e]
      · have := A hp0
        have e : x ⟨(), 0⟩ = 1 := by linarith
        have a1 : 1 ≤ (3 - t) / 2 := by linarith
        rw [min_eq_left a1, max_eq_right zero_le_one, e]
    · have := B (by linarith)
      have e : x ⟨(), 0⟩ = 0 := hp0.symm
      have a1 : (3 - t) / 2 ≤ 0 := by linarith
      rw [min_eq_right (by linarith), max_eq_left a1, e]
  have hexist : ∀ t : ℝ, (N.WE1 τ g0 t).Nonempty := by
    intro t
    obtain ⟨m0, m1, mA, mB⟩ := hm t
    set m := max 0 (min 1 ((3 - t) / 2)) with hmdef
    let xw : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then m else 1 - m
    have hx0 : xw ⟨(), 0⟩ = m := v0 _ _
    have hx1 : xw ⟨(), 1⟩ = 1 - m := v1 _ _
    refine ⟨xw, (hfeas xw).2 ⟨by rw [hx0]; exact m0, by rw [hx1]; linarith,
      by rw [hx0, hx1]; ring⟩, fun i p q hp => ?_⟩
    have hi : i = () := rfl
    subst hi
    obtain ⟨c0, c1⟩ := hpc t xw
    change Inst.pricedCost τ (N.single g0) (fun _ => t) xw ⟨(), p⟩ ≤
      Inst.pricedCost τ (N.single g0) (fun _ => t) xw ⟨(), q⟩
    change 0 < xw ⟨(), p⟩ at hp
    fin_cases p <;> fin_cases q
    · exact le_rfl
    · show Inst.pricedCost τ (N.single g0) (fun _ => t) xw ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => t) xw ⟨(), 1⟩
      have hp' : 0 < m := by
        have : 0 < xw ⟨(), 0⟩ := hp
        rwa [hx0] at this
      rw [c0, c1, hx0, hx1]; linarith [mA hp']
    · show Inst.pricedCost τ (N.single g0) (fun _ => t) xw ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => t) xw ⟨(), 0⟩
      have hp' : m < 1 := by
        have : 0 < xw ⟨(), 1⟩ := hp
        rw [hx1] at this; linarith
      rw [c0, c1, hx0, hx1]; linarith [mB hp']
    · exact le_rfl
  have hval : ∀ t : ℝ, ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x = max 0 (min 1 ((3 - t) / 2)) ∧
      T x = max 0 (min 1 ((3 - t) / 2)) * max 0 (min 1 ((3 - t) / 2)) +
        (1 - max 0 (min 1 ((3 - t) / 2)) + 2) * (1 - max 0 (min 1 ((3 - t) / 2))) := by
    intro t x hx
    have e0 := hwe t x hx
    obtain ⟨_, _, hs⟩ := (hfeas x).1 hx.1
    have e1 : x ⟨(), 1⟩ = 1 - x ⟨(), 0⟩ := by linarith
    exact ⟨by rw [hG, e0], by rw [hT, e1, e0]⟩
  have m0 : max (0 : ℝ) (min 1 ((3 - 0) / 2)) = 1 := by norm_num
  have m1 : max (0 : ℝ) (min 1 ((3 - 1) / 2)) = 1 := by norm_num
  have m2 : max (0 : ℝ) (min 1 ((3 - 2) / 2)) = 1 / 2 := by norm_num
  have m3 : max (0 : ℝ) (min 1 ((3 - 3) / 2)) = 0 := by norm_num
  refine ⟨fun t _ => ⟨hexist t, hwe t⟩, ?_, ?_⟩
  · intro x hx y hy z hz
    rw [(hval 0 x hx).1, (hval 1 y hy).1, (hval 2 z hz).1, m0, m1, m2]
    norm_num
  · intro x hx y hy z hz
    rw [(hval 1 x hx).2, (hval 2 y hy).2, (hval 3 z hz).2, m1, m2, m3]
    norm_num
