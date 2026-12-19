-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_2_two_roads_minimal_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:34:42.469245+00:00
-- url     : https://prove2.me/submissions/e6cdbea9-3bfa-4ed3-8e4c-78a89a07d221

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (a₁ a₂ b₁ b₂ g₁ g₂ D : ℝ) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hg : g₂ < g₁) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => D, d_pos := fun _ => hD }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then a₁ * x ⟨(), 0⟩ + b₁ else a₂ * x ⟨(), 1⟩ + b₂
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then g₁ else g₂
    (∀ l : ℝ, (N.WE1 τ g0 l).Nonempty ∧ ∀ x ∈ N.WE1 τ g0 l,
      x ⟨(), 0⟩ = max 0 (min D ((b₂ - b₁ + a₂ * D - l * (g₁ - g₂)) / (a₁ + a₂)))) ∧
    ∀ B : ℝ, g₂ * D ≤ B → B < g₁ * D →
      IsLeast {l : ℝ | 0 ≤ l ∧ ∃ x ∈ N.WE1 τ g0 l, N.G1 g0 x ≤ B}
        (max 0 ((b₂ - b₁ + a₂ * D - (a₁ + a₂) * ((B - g₂ * D) / (g₁ - g₂))) / (g₁ - g₂))) := by
  intro N τ g0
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
      x ⟨(), 0⟩ + x ⟨(), 1⟩ = D := by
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
  have v0 : ∀ (a b : ℝ), (if (0 : Fin 2) = 0 then a else b) = a := fun a b => by simp
  have v1 : ∀ (a b : ℝ), (if (1 : Fin 2) = 0 then a else b) = b := fun a b => by simp +decide
  have hpc : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 0⟩ = a₁ * x ⟨(), 0⟩ + b₁ + t * g₁ ∧
      Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 1⟩ = a₂ * x ⟨(), 1⟩ + b₂ + t * g₂ := by
    intro t x
    constructor
    · show τ x ⟨(), 0⟩ + ∑ _j : Unit, t * g0 ⟨(), 0⟩ = _
      rw [Fintype.sum_unique]
      show (if (0 : Fin 2) = 0 then a₁ * x ⟨(), 0⟩ + b₁ else a₂ * x ⟨(), 1⟩ + b₂) +
        t * (if (0 : Fin 2) = 0 then g₁ else g₂) = _
      rw [v0, v0]
    · show τ x ⟨(), 1⟩ + ∑ _j : Unit, t * g0 ⟨(), 1⟩ = _
      rw [Fintype.sum_unique]
      show (if (1 : Fin 2) = 0 then a₁ * x ⟨(), 0⟩ + b₁ else a₂ * x ⟨(), 1⟩ + b₂) +
        t * (if (1 : Fin 2) = 0 then g₁ else g₂) = _
      rw [v1, v1]
  have hG : ∀ x : N.Flow, x ∈ N.feasible →
      N.G1 g0 x = g₂ * D + (g₁ - g₂) * x ⟨(), 0⟩ := by
    intro x hx
    obtain ⟨_, _, hs⟩ := (hfeas x).1 hx
    show ∑ ip, g0 ip * x ip = _
    rw [hsum]
    show (if (0 : Fin 2) = 0 then g₁ else g₂) * x ⟨(), 0⟩ +
      (if (1 : Fin 2) = 0 then g₁ else g₂) * x ⟨(), 1⟩ = _
    rw [v0, v1]
    have : x ⟨(), 1⟩ = D - x ⟨(), 0⟩ := by linarith
    rw [this]; ring
  have hA : 0 < a₁ + a₂ := by linarith
  -- `m l` and its characterizing properties
  have hm : ∀ K : ℝ, 0 ≤ max 0 (min D (K / (a₁ + a₂))) ∧ max 0 (min D (K / (a₁ + a₂))) ≤ D ∧
      (0 < max 0 (min D (K / (a₁ + a₂))) → (a₁ + a₂) * max 0 (min D (K / (a₁ + a₂))) ≤ K) ∧
      (max 0 (min D (K / (a₁ + a₂))) < D → K ≤ (a₁ + a₂) * max 0 (min D (K / (a₁ + a₂)))) := by
    intro K
    have hK : (a₁ + a₂) * (K / (a₁ + a₂)) = K := by field_simp
    rcases le_total (K / (a₁ + a₂)) D with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total 0 (K / (a₁ + a₂)) with h2 | h2
      · rw [max_eq_right h2]
        exact ⟨h2, h1, fun _ => hK.le, fun _ => hK.ge⟩
      · rw [max_eq_left h2]
        refine ⟨le_rfl, hD.le, fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
        have := mul_nonpos_of_nonneg_of_nonpos hA.le h2  -- (a₁+a₂) * (K/(a₁+a₂)) ≤ 0
        rw [hK] at this
        linarith
    · rw [min_eq_left h1, max_eq_right hD.le]
      refine ⟨hD.le, le_rfl, fun _ => ?_, fun h => absurd h (lt_irrefl D)⟩
      have := mul_le_mul_of_nonneg_left h1 hA.le
      rw [hK] at this
      linarith
  have hwe : ∀ (l : ℝ), ∀ x ∈ N.WE1 τ g0 l,
      x ⟨(), 0⟩ = max 0 (min D ((b₂ - b₁ + a₂ * D - l * (g₁ - g₂)) / (a₁ + a₂))) := by
    intro l x hx
    set K := b₂ - b₁ + a₂ * D - l * (g₁ - g₂) with hKdef
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1⟩ := hpc l x
    have A : 0 < x ⟨(), 0⟩ → (a₁ + a₂) * x ⟨(), 0⟩ ≤ K := by
      intro hp
      have := hx.2 () 0 1 hp
      change Inst.pricedCost τ (N.single g0) (fun _ => l) x ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => l) x ⟨(), 1⟩ at this
      rw [c0, c1] at this
      have e : x ⟨(), 1⟩ = D - x ⟨(), 0⟩ := by linarith
      rw [e] at this
      rw [hKdef]; nlinarith
    have B : 0 < x ⟨(), 1⟩ → K ≤ (a₁ + a₂) * x ⟨(), 0⟩ := by
      intro hp
      have := hx.2 () 1 0 hp
      change Inst.pricedCost τ (N.single g0) (fun _ => l) x ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => l) x ⟨(), 0⟩ at this
      rw [c0, c1] at this
      have e : x ⟨(), 1⟩ = D - x ⟨(), 0⟩ := by linarith
      rw [e] at this
      rw [hKdef]; nlinarith
    have hK : (a₁ + a₂) * (K / (a₁ + a₂)) = K := by field_simp
    rcases h0.lt_or_eq with hp0 | hp0
    · rcases h1.lt_or_eq with hp1 | hp1
      · have e : x ⟨(), 0⟩ = K / (a₁ + a₂) := by
          rw [eq_div_iff hA.ne']; linarith [A hp0, B hp1]
        have a1 : K / (a₁ + a₂) ≤ D := by rw [← e]; linarith
        have a2 : 0 ≤ K / (a₁ + a₂) := by rw [← e]; exact h0
        rw [min_eq_right a1, max_eq_right a2, e]
      · have := A hp0
        have e : x ⟨(), 0⟩ = D := by linarith
        have a1 : D ≤ K / (a₁ + a₂) := by
          rw [le_div_iff₀ hA]; rw [e] at this; linarith
        rw [min_eq_left a1, max_eq_right hD.le, e]
    · have := B (by linarith)
      have e : x ⟨(), 0⟩ = 0 := hp0.symm
      rw [e] at this
      have a1 : K / (a₁ + a₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le
      rw [min_eq_right (a1.trans hD.le), max_eq_left a1, e]
  have hexist : ∀ l : ℝ, (N.WE1 τ g0 l).Nonempty := by
    intro l
    obtain ⟨m0, m1, mA, mB⟩ := hm (b₂ - b₁ + a₂ * D - l * (g₁ - g₂))
    set m := max 0 (min D ((b₂ - b₁ + a₂ * D - l * (g₁ - g₂)) / (a₁ + a₂))) with hmdef
    let xw : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then m else D - m
    have hx0 : xw ⟨(), 0⟩ = m := v0 _ _
    have hx1 : xw ⟨(), 1⟩ = D - m := v1 _ _
    refine ⟨xw, (hfeas xw).2 ⟨by rw [hx0]; exact m0, by rw [hx1]; linarith,
      by rw [hx0, hx1]; ring⟩, fun i p q hp => ?_⟩
    have hi : i = () := rfl
    subst hi
    obtain ⟨c0, c1⟩ := hpc l xw
    change Inst.pricedCost τ (N.single g0) (fun _ => l) xw ⟨(), p⟩ ≤
      Inst.pricedCost τ (N.single g0) (fun _ => l) xw ⟨(), q⟩
    change 0 < xw ⟨(), p⟩ at hp
    fin_cases p <;> fin_cases q
    · exact le_rfl
    · show Inst.pricedCost τ (N.single g0) (fun _ => l) xw ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => l) xw ⟨(), 1⟩
      have hp' : 0 < m := by
        have : 0 < xw ⟨(), 0⟩ := hp
        rwa [hx0] at this
      rw [c0, c1, hx0, hx1]; nlinarith [mA hp']
    · show Inst.pricedCost τ (N.single g0) (fun _ => l) xw ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => l) xw ⟨(), 0⟩
      have hp' : m < D := by
        have : 0 < xw ⟨(), 1⟩ := hp
        rw [hx1] at this; linarith
      rw [c0, c1, hx0, hx1]; nlinarith [mB hp']
    · exact le_rfl
  refine ⟨fun l => ⟨hexist l, hwe l⟩, fun B hB1 hB2 => ?_⟩
  have hΔ : 0 < g₁ - g₂ := by linarith
  set s := (B - g₂ * D) / (g₁ - g₂) with hsdef
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hΔ.le
  have hsD : s < D := by rw [hsdef, div_lt_iff₀ hΔ]; nlinarith
  have hGB : ∀ x ∈ N.feasible, (N.G1 g0 x ≤ B ↔ x ⟨(), 0⟩ ≤ s) := by
    intro x hx
    rw [hG x hx, hsdef, le_div_iff₀ hΔ]
    constructor <;> intro h <;> nlinarith
  set lstar := max 0 ((b₂ - b₁ + a₂ * D - (a₁ + a₂) * s) / (g₁ - g₂)) with hlstar
  constructor
  · refine ⟨le_max_left _ _, ?_⟩
    obtain ⟨x, hx⟩ := hexist lstar
    refine ⟨x, hx, (hGB x hx.1).2 ?_⟩
    rw [hwe lstar x hx]
    have hl : (b₂ - b₁ + a₂ * D - (a₁ + a₂) * s) / (g₁ - g₂) ≤ lstar := le_max_right _ _
    rw [div_le_iff₀ hΔ] at hl
    have hK : (b₂ - b₁ + a₂ * D - lstar * (g₁ - g₂)) / (a₁ + a₂) ≤ s := by
      rw [div_le_iff₀ hA]; nlinarith
    exact max_le hs0 ((min_le_right _ _).trans hK)
  · rintro l ⟨hl0, x, hx, hxB⟩
    have h1 := (hGB x hx.1).1 hxB
    rw [hwe l x hx] at h1
    have h2 : min D ((b₂ - b₁ + a₂ * D - l * (g₁ - g₂)) / (a₁ + a₂)) ≤ s :=
      (le_max_right _ _).trans h1
    have h3 : (b₂ - b₁ + a₂ * D - l * (g₁ - g₂)) / (a₁ + a₂) ≤ s := by
      rcases min_choice D ((b₂ - b₁ + a₂ * D - l * (g₁ - g₂)) / (a₁ + a₂)) with h | h
      · rw [h] at h2; linarith
      · rwa [h] at h2
    rw [div_le_iff₀ hA] at h3
    refine max_le hl0 ?_
    rw [div_le_iff₀ hΔ]
    nlinarith
