-- Prove2me | solution 1 for CarbonPricingTraffic.example_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:26:27.930495+00:00
-- url     : https://prove2.me/submissions/cacee37f-9297-4568-b920-06bb40c5c89d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic.Ex61

/-- The Braess part for prices `t ≥ 12`: the zig-zag path is unused and both outer paths carry 2. -/
theorem core_high (t F0 F1 F2 : ℝ) (ht : 12 ≤ t) (h0 : 0 ≤ F0) (h1 : 0 ≤ F1) (h2 : 0 ≤ F2)
    (hs : F0 + F1 + F2 = 4)
    (m01 : 0 < F0 → 1 + (F0 + F2) ^ 4 / 4 + 17 ≤ 17 + (1 + (F1 + F2) ^ 4 / 4))
    (m02 : 0 < F0 → 1 + (F0 + F2) ^ 4 / 4 + 17 ≤ 1 + (F0 + F2) ^ 4 / 4 + t + (1 + (F1 + F2) ^ 4 / 4))
    (m10 : 0 < F1 → 17 + (1 + (F1 + F2) ^ 4 / 4) ≤ 1 + (F0 + F2) ^ 4 / 4 + 17)
    (m12 : 0 < F1 → 17 + (1 + (F1 + F2) ^ 4 / 4) ≤ 1 + (F0 + F2) ^ 4 / 4 + t + (1 + (F1 + F2) ^ 4 / 4))
    (m20 : 0 < F2 → 1 + (F0 + F2) ^ 4 / 4 + t + (1 + (F1 + F2) ^ 4 / 4) ≤ 1 + (F0 + F2) ^ 4 / 4 + 17)
    (m21 : 0 < F2 → 1 + (F0 + F2) ^ 4 / 4 + t + (1 + (F1 + F2) ^ 4 / 4) ≤ 17 + (1 + (F1 + F2) ^ 4 / 4)) :
    F0 = 2 ∧ F1 = 2 ∧ F2 = 0 := by
  have hF2 : F2 = 0 := by
    rcases h2.lt_or_eq with h2' | h2'
    · exfalso
      have hb := m20 h2'
      have ha := m21 h2'
      -- (F1+F2)^4 ≤ 16 and (F0+F2)^4 ≤ 16, so both sums are ≤ 2
      have hb2 : F1 + F2 ≤ 2 := by
        by_contra hc; push_neg at hc
        have : (2 : ℝ) ^ 4 < (F1 + F2) ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
        linarith
      have ha2 : F0 + F2 ≤ 2 := by
        by_contra hc; push_neg at hc
        have : (2 : ℝ) ^ 4 < (F0 + F2) ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
        linarith
      linarith
    · exact h2'.symm
  subst hF2
  simp only [add_zero] at *
  rcases h0.lt_or_eq with h0' | h0'
  · rcases h1.lt_or_eq with h1' | h1'
    · have e1 := m01 h0'
      have e2 := m10 h1'
      have hpow : F0 ^ 4 = F1 ^ 4 := by linarith
      have : F0 = F1 := (pow_left_inj₀ h0 h1 (by norm_num : (4 : ℕ) ≠ 0)).1 hpow
      refine ⟨by linarith, by linarith, trivial⟩
    · exfalso
      have e1 := m01 h0'
      rw [← h1'] at e1 hs
      have : F0 = 4 := by linarith
      subst this; norm_num at e1
  · exfalso
    have hF1 : 0 < F1 := by linarith
    have e2 := m10 hF1
    rw [← h0'] at e2 hs
    have : F1 = 4 := by linarith
    subst this; norm_num at e2

/-- The Braess part at the price `t = 399/64`: all three paths are used, with flows `3/2, 3/2, 1`. -/
theorem core_low (F0 F1 F2 : ℝ) (h0 : 0 ≤ F0) (h1 : 0 ≤ F1) (h2 : 0 ≤ F2)
    (hs : F0 + F1 + F2 = 4)
    (m01 : 0 < F0 → 1 + (F0 + F2) ^ 4 / 4 + 17 ≤ 17 + (1 + (F1 + F2) ^ 4 / 4))
    (m02 : 0 < F0 → 1 + (F0 + F2) ^ 4 / 4 + 17 ≤ 1 + (F0 + F2) ^ 4 / 4 + 399 / 64 + (1 + (F1 + F2) ^ 4 / 4))
    (m10 : 0 < F1 → 17 + (1 + (F1 + F2) ^ 4 / 4) ≤ 1 + (F0 + F2) ^ 4 / 4 + 17)
    (m12 : 0 < F1 → 17 + (1 + (F1 + F2) ^ 4 / 4) ≤ 1 + (F0 + F2) ^ 4 / 4 + 399 / 64 + (1 + (F1 + F2) ^ 4 / 4))
    (m20 : 0 < F2 → 1 + (F0 + F2) ^ 4 / 4 + 399 / 64 + (1 + (F1 + F2) ^ 4 / 4) ≤ 1 + (F0 + F2) ^ 4 / 4 + 17)
    (m21 : 0 < F2 → 1 + (F0 + F2) ^ 4 / 4 + 399 / 64 + (1 + (F1 + F2) ^ 4 / 4) ≤ 17 + (1 + (F1 + F2) ^ 4 / 4)) :
    F0 = 3 / 2 ∧ F1 = 3 / 2 ∧ F2 = 1 := by
  have hF2 : 0 < F2 := by
    rcases h2.lt_or_eq with h2' | h2'
    · exact h2'
    · exfalso
      subst h2'
      simp only [add_zero] at *
      rcases h0.lt_or_eq with h0' | h0'
      · rcases h1.lt_or_eq with h1' | h1'
        · have e1 := m01 h0'
          have e2 := m10 h1'
          have hpow : F0 ^ 4 = F1 ^ 4 := by linarith
          have : F0 = F1 := (pow_left_inj₀ h0 h1 (by norm_num : (4 : ℕ) ≠ 0)).1 hpow
          have hF0 : F0 = 2 := by linarith
          have hF1 : F1 = 2 := by linarith
          have e3 := m02 h0'
          rw [hF0, hF1] at e3; norm_num at e3
        · rw [← h1'] at m02 hs
          have hF0 : F0 = 4 := by linarith
          have e3 := m02 (by linarith)
          rw [hF0] at e3; norm_num at e3
      · have hF1 : 0 < F1 := by linarith
        rw [← h0'] at m12 hs
        have hF1' : F1 = 4 := by linarith
        have e3 := m12 hF1
        rw [hF1'] at e3; norm_num at e3
  have hb := m20 hF2
  have ha := m21 hF2
  have hF0 : 0 < F0 := by
    by_contra hc
    have : F0 = 0 := le_antisymm (not_lt.1 hc) h0
    subst this
    have : F1 + F2 = 4 := by linarith
    rw [this] at hb; norm_num at hb <;> linarith
  have hF1 : 0 < F1 := by
    by_contra hc
    have : F1 = 0 := le_antisymm (not_lt.1 hc) h1
    subst this
    have : F0 + F2 = 4 := by linarith
    rw [this] at ha; norm_num at ha <;> linarith
  have eb := m02 hF0
  have ea := m12 hF1
  have hb4 : (F1 + F2) ^ 4 = (5 / 2) ^ 4 := by linarith
  have ha4 : (F0 + F2) ^ 4 = (5 / 2) ^ 4 := by linarith
  have hb' : F1 + F2 = 5 / 2 := (pow_left_inj₀ (by linarith) (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)).1 hb4
  have ha' : F0 + F2 = 5 / 2 := (pow_left_inj₀ (by linarith) (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)).1 ha4
  refine ⟨by linarith, by linarith, by linarith⟩

end CarbonPricingTraffic.Ex61

open CarbonPricingTraffic CarbonPricingTraffic.Ex61 in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3 × Fin 2, d := fun _ => 4, d_pos := fun _ => four_pos }
    let A : ℝ → ℝ := fun z => 1 + z ^ 4 / 4
    let a : N.Flow → ℝ := fun x => ∑ w : Fin 2, (x ⟨(), (0, w)⟩ + x ⟨(), (2, w)⟩)
    let b : N.Flow → ℝ := fun x => ∑ w : Fin 2, (x ⟨(), (1, w)⟩ + x ⟨(), (2, w)⟩)
    let τ : N.Flow → N.Flow := fun x ip =>
      (if ip.2.1 = 0 then A (a x) + 17 else if ip.2.1 = 1 then 17 + A (b x) else A (a x) + A (b x)) +
        (if ip.2.2 = 0 then 16 else 1)
    let g0 : N.Path → ℝ := fun ip => (if ip.2.1 = 2 then 1 else 0) + (if ip.2.2 = 1 then 1 else 0)
    let TT : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∃ x : ℝ → N.Flow, ∀ t, 0 ≤ t → x t ∈ N.WE1 τ g0 t) ∧
    ∀ x : ℝ → N.Flow, (∀ t, 0 ≤ t → x t ∈ N.WE1 τ g0 t) →
      ¬ ConvexOn ℝ (Set.Ici 0) (fun t => N.G1 g0 (x t)) ∧
      ¬ ConcaveOn ℝ (Set.Ici 0) (fun t => N.G1 g0 (x t)) ∧
      ¬ MonotoneOn (fun t => TT (x t)) (Set.Ici 0) ∧
      ¬ AntitoneOn (fun t => TT (x t)) (Set.Ici 0) := by
  intro N A a b τ g0 TT
  -- unpacking the equilibrium conditions
  have ext : ∀ t (x : N.Flow), x ∈ N.WE1 τ g0 t →
      (∀ k w, 0 ≤ x ⟨(), (k, w)⟩) ∧ (∑ k : Fin 3, ∑ w : Fin 2, x ⟨(), (k, w)⟩ = 4) ∧
      (∀ k w k' w', 0 < x ⟨(), (k, w)⟩ →
        τ x ⟨(), (k, w)⟩ + t * g0 ⟨(), (k, w)⟩ ≤ τ x ⟨(), (k', w')⟩ + t * g0 ⟨(), (k', w')⟩) := by
    intro t x hx
    obtain ⟨⟨h0, hd⟩, hw⟩ := hx
    refine ⟨fun k w => h0 _, ?_, fun k w k' w' hp => ?_⟩
    · have := hd ()
      rw [Fintype.sum_prod_type] at this
      exact this
    · have := hw () (k, w) (k', w') hp
      simpa [Inst.pricedCost, Inst.single] using this
  have f01 : (0 : Fin 3) ≠ 1 := by decide
  have f02 : (0 : Fin 3) ≠ 2 := by decide
  have f12 : (1 : Fin 3) ≠ 2 := by decide
  have f10 : (1 : Fin 3) ≠ 0 := by decide
  have f20 : (2 : Fin 3) ≠ 0 := by decide
  have f21 : (2 : Fin 3) ≠ 1 := by decide
  have g01 : (0 : Fin 2) ≠ 1 := by decide
  have g10 : (1 : Fin 2) ≠ 0 := by decide
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = ∑ k : Fin 3, ∑ w : Fin 2, f ⟨(), (k, w)⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fintype.sum_prod_type]
  have hG : ∀ x : N.Flow, N.G1 g0 x =
      x ⟨(), (0, 1)⟩ + x ⟨(), (1, 1)⟩ + x ⟨(), (2, 0)⟩ + 2 * x ⟨(), (2, 1)⟩ := by
    intro x
    simp only [Inst.G1]
    rw [hsum]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, g0, f01, f02, f12, f10, f20, f21, g01, g10,
      if_true, if_false]
    ring
  have hTT : ∀ x : N.Flow, TT x = ∑ k : Fin 3, ∑ w : Fin 2, τ x ⟨(), (k, w)⟩ * x ⟨(), (k, w)⟩ :=
    fun x => hsum _
  set B : ℝ → N.Flow → Fin 3 → ℝ := fun t x k =>
    if k = 0 then A (a x) + 17 else if k = 1 then 17 + A (b x) else A (a x) + A (b x) + t with hBdef
  have hc : ∀ t (x : N.Flow) (k : Fin 3) (w : Fin 2), τ x ⟨(), (k, w)⟩ + t * g0 ⟨(), (k, w)⟩ =
      B t x k + (if w = 0 then 16 else 1 + t) := by
    intro t x k w
    fin_cases k <;> fin_cases w <;> simp [τ, g0, B] <;> ring
  -- prices below 15: only the lower `w`–`t` edge is used
  have low : ∀ t, t < 15 → ∀ x ∈ N.WE1 τ g0 t,
      (∀ k, x ⟨(), (k, 0)⟩ = 0) ∧ a x = x ⟨(), (0, 1)⟩ + x ⟨(), (2, 1)⟩ ∧
      b x = x ⟨(), (1, 1)⟩ + x ⟨(), (2, 1)⟩ ∧
      x ⟨(), (0, 1)⟩ + x ⟨(), (1, 1)⟩ + x ⟨(), (2, 1)⟩ = 4 ∧
      ∀ k k', 0 < x ⟨(), (k, 1)⟩ → B t x k ≤ B t x k' := by
    intro t ht x hx
    obtain ⟨h0, hd, hw⟩ := ext t x hx
    have hz : ∀ k, x ⟨(), (k, 0)⟩ = 0 := by
      intro k
      by_contra hne
      have hp : 0 < x ⟨(), (k, 0)⟩ := lt_of_le_of_ne (h0 k 0) (Ne.symm hne)
      have := hw k 0 k 1 hp
      rw [hc, hc] at this
      simp only [g10, if_true, if_false] at this
      linarith
    refine ⟨hz, ?_, ?_, ?_, fun k k' hp => ?_⟩
    · simp only [a, Fin.sum_univ_two, hz]; ring
    · simp only [b, Fin.sum_univ_two, hz]; ring
    · simp only [Fin.sum_univ_three, Fin.sum_univ_two, hz] at hd; linarith
    · have := hw k 1 k' 1 hp
      rw [hc, hc] at this
      linarith
  -- prices above 15: only the upper `w`–`t` edge is used
  have high : ∀ t, 15 < t → ∀ x ∈ N.WE1 τ g0 t,
      (∀ k, x ⟨(), (k, 1)⟩ = 0) ∧ a x = x ⟨(), (0, 0)⟩ + x ⟨(), (2, 0)⟩ ∧
      b x = x ⟨(), (1, 0)⟩ + x ⟨(), (2, 0)⟩ ∧
      x ⟨(), (0, 0)⟩ + x ⟨(), (1, 0)⟩ + x ⟨(), (2, 0)⟩ = 4 ∧
      ∀ k k', 0 < x ⟨(), (k, 0)⟩ → B t x k ≤ B t x k' := by
    intro t ht x hx
    obtain ⟨h0, hd, hw⟩ := ext t x hx
    have hz : ∀ k, x ⟨(), (k, 1)⟩ = 0 := by
      intro k
      by_contra hne
      have hp : 0 < x ⟨(), (k, 1)⟩ := lt_of_le_of_ne (h0 k 1) (Ne.symm hne)
      have := hw k 1 k 0 hp
      rw [hc, hc] at this
      simp only [g10, if_true, if_false] at this
      linarith
    refine ⟨hz, ?_, ?_, ?_, fun k k' hp => ?_⟩
    · simp only [a, Fin.sum_univ_two, hz]; ring
    · simp only [b, Fin.sum_univ_two, hz]; ring
    · simp only [Fin.sum_univ_three, Fin.sum_univ_two, hz] at hd; linarith
    · have := hw k 0 k' 0 hp
      rw [hc, hc] at this
      linarith
  have hB0 : ∀ t x, B t x 0 = A (a x) + 17 := fun t x => by simp [B]
  have hB1 : ∀ t x, B t x 1 = 17 + A (b x) := fun t x => by simp [B, f10]
  have hB2 : ∀ t x, B t x 2 = A (a x) + A (b x) + t := fun t x => by simp [B, f20, f21]
  have hτ : ∀ x k w, τ x ⟨(), (k, w)⟩ = B 0 x k + (if w = 0 then 16 else 1) := by
    intro x k w
    have := hc 0 x k w
    simp only [zero_mul, add_zero] at this
    rw [this]
  have hTT' : ∀ x : N.Flow, TT x =
      (B 0 x 0 + 16) * x ⟨(), (0, 0)⟩ + (B 0 x 0 + 1) * x ⟨(), (0, 1)⟩ +
      ((B 0 x 1 + 16) * x ⟨(), (1, 0)⟩ + (B 0 x 1 + 1) * x ⟨(), (1, 1)⟩) +
      ((B 0 x 2 + 16) * x ⟨(), (2, 0)⟩ + (B 0 x 2 + 1) * x ⟨(), (2, 1)⟩) := by
    intro x
    rw [hTT]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, hτ, g10, if_true, if_false]
  -- values for prices in [12, 15)
  have val_mid : ∀ t, 12 ≤ t → t < 15 → ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x = 4 ∧ TT x = 92 := by
    intro t h12 h15 x hx
    obtain ⟨hz, ha, hb, hs, hm⟩ := low t h15 x hx
    have h0 := (ext t x hx).1
    obtain ⟨e0, e1, e2⟩ := core_high t _ _ _ h12 (h0 0 1) (h0 1 1) (h0 2 1) hs
      (fun h => by have := hm 0 1 h; rw [hB0, hB1, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 0 2 h; rw [hB0, hB2, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 1 0 h; rw [hB1, hB0, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 1 2 h; rw [hB1, hB2, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 2 0 h; rw [hB2, hB0, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 2 1 h; rw [hB2, hB1, ha, hb] at this; simp only [A] at this; linarith)
    refine ⟨?_, ?_⟩
    · rw [hG, e0, e1, e2, hz 2]; norm_num
    · rw [hTT', hB0, hB1, hB2, ha, hb, e0, e1, e2, hz 0, hz 1, hz 2]; simp only [A]; norm_num
  have val_16 : ∀ x ∈ N.WE1 τ g0 16, N.G1 g0 x = 0 ∧ TT x = 152 := by
    intro x hx
    obtain ⟨hz, ha, hb, hs, hm⟩ := high 16 (by norm_num) x hx
    have h0 := (ext 16 x hx).1
    obtain ⟨e0, e1, e2⟩ := core_high 16 _ _ _ (by norm_num) (h0 0 0) (h0 1 0) (h0 2 0) hs
      (fun h => by have := hm 0 1 h; rw [hB0, hB1, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 0 2 h; rw [hB0, hB2, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 1 0 h; rw [hB1, hB0, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 1 2 h; rw [hB1, hB2, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 2 0 h; rw [hB2, hB0, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 2 1 h; rw [hB2, hB1, ha, hb] at this; simp only [A] at this; linarith)
    refine ⟨?_, ?_⟩
    · rw [hG, hz 0, hz 1, hz 2, e2]; norm_num
    · rw [hTT', hB0, hB1, hB2, ha, hb, e0, e1, e2, hz 0, hz 1, hz 2]; simp only [A]; norm_num
  have val_l : ∀ x ∈ N.WE1 τ g0 (399 / 64), N.G1 g0 x = 5 ∧ TT x = 6965 / 64 := by
    intro x hx
    obtain ⟨hz, ha, hb, hs, hm⟩ := low (399 / 64) (by norm_num) x hx
    have h0 := (ext _ x hx).1
    obtain ⟨e0, e1, e2⟩ := core_low _ _ _ (h0 0 1) (h0 1 1) (h0 2 1) hs
      (fun h => by have := hm 0 1 h; rw [hB0, hB1, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 0 2 h; rw [hB0, hB2, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 1 0 h; rw [hB1, hB0, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 1 2 h; rw [hB1, hB2, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 2 0 h; rw [hB2, hB0, ha, hb] at this; simp only [A] at this; linarith)
      (fun h => by have := hm 2 1 h; rw [hB2, hB1, ha, hb] at this; simp only [A] at this; linarith)
    refine ⟨?_, ?_⟩
    · rw [hG, e0, e1, e2, hz 2]; norm_num
    · rw [hTT', hB0, hB1, hB2, ha, hb, e0, e1, e2, hz 0, hz 1, hz 2]; simp only [A]; norm_num
  -- an explicit equilibrium for every price
  set r : ℝ → ℝ := fun t => if t ≤ 12 then Real.sqrt (Real.sqrt (64 - 4 * t)) else 2 with hr
  have hr4 : ∀ t, 0 ≤ t → t ≤ 12 → r t ^ 4 = 64 - 4 * t := by
    intro t h0 h12
    simp only [r, if_pos h12]
    have h1 : 0 ≤ 64 - 4 * t := by linarith
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h1]
  have hr0 : ∀ t, 0 ≤ r t := fun t => by
    simp only [r]; split_ifs
    · exact Real.sqrt_nonneg _
    · norm_num
  have hr23 : ∀ t, 0 ≤ t → 2 ≤ r t ∧ r t ≤ 3 := by
    intro t h0
    by_cases h12 : t ≤ 12
    · have h4 := hr4 t h0 h12
      have hn := hr0 t
      constructor
      · by_contra hc; push_neg at hc
        have : r t ^ 4 < 2 ^ 4 := pow_lt_pow_left₀ hc hn (by norm_num)
        linarith
      · by_contra hc; push_neg at hc
        have : (3 : ℝ) ^ 4 < r t ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
        linarith
    · simp only [r, if_neg h12]; norm_num
  set X : ℝ → N.Flow := fun t ip =>
    (if t ≤ 15 then (if ip.2.2 = 1 then 1 else 0) else (if ip.2.2 = 0 then 1 else 0)) *
      (if ip.2.1 = 2 then 2 * r t - 4 else 4 - r t) with hX
  have hXa : ∀ t, a (X t) = r t := by
    intro t
    simp only [a, X, Fin.sum_univ_two, f02, f12, f20, f21, g01, g10, if_true, if_false]
    split_ifs <;> ring
  have hXb : ∀ t, b (X t) = r t := by
    intro t
    simp only [b, X, Fin.sum_univ_two, f02, f12, f20, f21, g01, g10, if_true, if_false]
    split_ifs <;> ring
  have hXeq : ∀ t, 0 ≤ t → X t ∈ N.WE1 τ g0 t := by
    intro t ht
    obtain ⟨hr2, hr3⟩ := hr23 t ht
    have hW0 : ∀ w : Fin 2, 0 ≤ (if t ≤ 15 then (if w = 1 then (1 : ℝ) else 0) else (if w = 0 then 1 else 0)) := by
      intro w; split_ifs <;> norm_num
    have hF0 : ∀ k : Fin 3, 0 ≤ (if k = 2 then 2 * r t - 4 else 4 - r t) := by
      intro k; split_ifs <;> linarith
    refine ⟨⟨fun ip => mul_nonneg (hW0 _) (hF0 _), fun i => ?_⟩, fun i p q hp => ?_⟩
    · show ∑ p : Fin 3 × Fin 2, X t ⟨i, p⟩ = 4
      rw [Fintype.sum_prod_type]
      simp only [X, Fin.sum_univ_three, Fin.sum_univ_two, f02, f12, f20, f21, g01, g10, if_true, if_false]
      split_ifs <;> ring
    · obtain ⟨k, w⟩ := p
      obtain ⟨k', w'⟩ := q
      cases i
      have hcost : ∀ (k : Fin 3) (w : Fin 2), Inst.pricedCost τ (N.single g0) (fun _ => t) (X t) ⟨(), (k, w)⟩ =
          B t (X t) k + (if w = 0 then 16 else 1 + t) := by
        intro k w; rw [← hc]; simp [Inst.pricedCost, Inst.single]
      rw [hcost, hcost]
      have hp' : 0 < X t ⟨(), (k, w)⟩ := hp
      simp only [X] at hp'
      have hWp := pos_of_mul_pos_left hp' (hF0 k)
      have hFp := pos_of_mul_pos_right hp' (hW0 w)
      -- the `w`–`t` part
      have hV : (if w = 0 then (16 : ℝ) else 1 + t) ≤ (if w' = 0 then 16 else 1 + t) := by
        by_cases h15 : t ≤ 15
        · simp only [h15, if_true] at hWp
          fin_cases w <;> fin_cases w' <;> simp at hWp ⊢ <;> linarith
        · simp only [h15, if_false] at hWp
          fin_cases w <;> fin_cases w' <;> simp at hWp ⊢ <;> linarith
      -- the Braess part
      have hBk : B t (X t) k ≤ B t (X t) k' := by
        by_cases h12 : t ≤ 12
        · have hA : A (r t) = 17 - t := by simp only [A]; rw [hr4 t ht h12]; ring
          fin_cases k <;> fin_cases k' <;> simp [B, hXa, hXb, hA, f10, f20, f21] <;> linarith
        · have hr2' : r t = 2 := by simp only [r, if_neg h12]
          have hA : A (r t) = 5 := by simp only [A]; rw [hr2']; norm_num
          fin_cases k <;> fin_cases k' <;> simp [B, hXa, hXb, hA, f10, f20, f21] at hFp ⊢ <;>
            first | linarith | (rw [hr2'] at hFp; norm_num at hFp)
      linarith
  refine ⟨⟨X, hXeq⟩, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro hconv
    have h := hconv.2 (show (12 : ℝ) ∈ Set.Ici 0 by norm_num) (show (16 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      (show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num)
    have e : (3 / 4 : ℝ) • (12 : ℝ) + (1 / 4 : ℝ) • (16 : ℝ) = 13 := by norm_num
    simp only [e] at h
    rw [(val_mid 13 (by norm_num) (by norm_num) _ (hx 13 (by norm_num))).1,
      (val_mid 12 le_rfl (by norm_num) _ (hx 12 (by norm_num))).1,
      (val_16 _ (hx 16 (by norm_num))).1] at h
    norm_num at h
  · intro hconc
    have h := hconc.2 (show (399 / 64 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show (13 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show (0 : ℝ) ≤ 64 / 433 by norm_num) (show (0 : ℝ) ≤ 369 / 433 by norm_num)
      (show (64 / 433 : ℝ) + 369 / 433 = 1 by norm_num)
    have e : (64 / 433 : ℝ) • (399 / 64 : ℝ) + (369 / 433 : ℝ) • (13 : ℝ) = 12 := by norm_num
    simp only [e] at h
    rw [(val_mid 13 (by norm_num) (by norm_num) _ (hx 13 (by norm_num))).1,
      (val_mid 12 le_rfl (by norm_num) _ (hx 12 (by norm_num))).1,
      (val_l _ (hx _ (by norm_num))).1] at h
    norm_num at h
  · intro hmono
    have h := hmono (a := 399 / 64) (b := 12) (by norm_num) (by norm_num) (by norm_num)
    simp only at h
    rw [(val_mid 12 le_rfl (by norm_num) _ (hx 12 (by norm_num))).2,
      (val_l _ (hx _ (by norm_num))).2] at h
    norm_num at h
  · intro hanti
    have h := hanti (a := 12) (b := 16) (by norm_num) (by norm_num) (by norm_num)
    simp only at h
    rw [(val_mid 12 le_rfl (by norm_num) _ (hx 12 (by norm_num))).2,
      (val_16 _ (hx 16 (by norm_num))).2] at h
    norm_num at h
