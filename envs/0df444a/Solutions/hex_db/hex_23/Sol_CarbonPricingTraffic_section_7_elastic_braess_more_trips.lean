-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_elastic_braess_more_trips
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:30:09.529647+00:00
-- url     : https://prove2.me/submissions/09633af4-e337-4c00-b35f-9665bf356a9d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_04.hex_71.Thm_CarbonPricingTraffic_section_7_elastic_demand_unique

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if ip.2 = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1
      else if ip.2 = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
      else (x ⟨(), 0⟩ + x ⟨(), 2⟩) + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
    let g0 : N.Path → ℝ := fun ip => if ip.2 = 2 then 1 else 0
    let c : ℝ → N.Flow → N.Flow := fun t => Inst.pricedCost τ (N.single g0) (fun _ => t)
    let π : ℝ → N.Flow → ℝ := fun t z => Finset.univ.inf' Finset.univ_nonempty
      (fun p : Fin 3 => c t z ⟨(), p⟩)
    let Eq : ℝ → ℝ → N.Flow → Prop := fun t d x =>
      ∃ hd : 0 < d, ({ N with d := fun _ => d, d_pos := fun _ => hd } : Inst).IsWardrop (c t) x ∧
        d = 3 - π t x
    ((∃ d x, Eq 0 d x) ∧ ∀ d x, Eq 0 d x → d = 1 ∧ π 0 x = 2) ∧
    ((∃ d x, Eq 1 d x) ∧ ∀ d x, Eq 1 d x → d = 4 / 3 ∧ π 1 x = 5 / 3) := by
  intro N τ g0 c π Eq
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
  have hc : ∀ (t : ℝ) (x : N.Flow) (ip : N.Path), c t x ip = τ x ip + t * g0 ip := by
    intro t x ip
    simp only [c, Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
  have c0 : ∀ t (x : N.Flow), c t x ⟨(), 0⟩ = x ⟨(), 0⟩ + x ⟨(), 2⟩ + 1 := by
    intro t x; rw [hc]
    show (if (0 : Fin 3) = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1 else _) +
      t * (if (0 : Fin 3) = 2 then (1 : ℝ) else 0) = _
    simp
  have c1 : ∀ t (x : N.Flow), c t x ⟨(), 1⟩ = x ⟨(), 1⟩ + x ⟨(), 2⟩ + 1 := by
    intro t x; rw [hc]
    show (if (1 : Fin 3) = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1
      else if (1 : Fin 3) = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩) else _) +
      t * (if (1 : Fin 3) = 2 then (1 : ℝ) else 0) = _
    simp; ring
  have c2 : ∀ t (x : N.Flow), c t x ⟨(), 2⟩ = x ⟨(), 0⟩ + x ⟨(), 1⟩ + 2 * x ⟨(), 2⟩ + t := by
    intro t x; rw [hc]
    show (if (2 : Fin 3) = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1
      else if (2 : Fin 3) = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
      else (x ⟨(), 0⟩ + x ⟨(), 2⟩) + (x ⟨(), 1⟩ + x ⟨(), 2⟩)) +
      t * (if (2 : Fin 3) = 2 then (1 : ℝ) else 0) = _
    simp; ring
  -- monotonicity of every priced cost
  have hmon : ∀ t, ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) →
      0 ≤ ∑ ip, (c t x ip - c t y ip) * (x ip - y ip) := by
    intro t x y _ _
    rw [hsum, c0, c0, c1, c1, c2, c2]
    nlinarith [sq_nonneg (x ⟨(), 0⟩ - y ⟨(), 0⟩ + (x ⟨(), 2⟩ - y ⟨(), 2⟩)),
      sq_nonneg (x ⟨(), 1⟩ - y ⟨(), 1⟩ + (x ⟨(), 2⟩ - y ⟨(), 2⟩))]
  -- the minimum cost of an explicit flow
  have hπ : ∀ t (x : N.Flow) (v : ℝ), (∀ p : Fin 3, v ≤ c t x ⟨(), p⟩) →
      (∃ p : Fin 3, c t x ⟨(), p⟩ = v) → π t x = v := by
    intro t x v hlow ⟨p, hp⟩
    apply le_antisymm
    · rw [← hp]; exact Finset.inf'_le _ (Finset.mem_univ p)
    · exact Finset.le_inf' _ _ fun q _ => hlow q
  have hp3 : ∀ P : Fin 3 → Prop, P 0 → P 1 → P 2 → ∀ p, P p := by
    intro P h0 h1 h2 p; fin_cases p <;> assumption
  -- uniqueness via the elastic-demand uniqueness theorem
  have huniq : ∀ t (d₁ d₂ : ℝ) (x y : N.Flow), Eq t d₁ x → Eq t d₂ y →
      d₁ = d₂ ∧ π t x = π t y := by
    intro t d₁ d₂ x y ⟨h₁, hx, e₁⟩ ⟨h₂, hy, e₂⟩
    have := section_7_elastic_demand_unique N (c t) (hmon t) (fun _ u => 3 - u)
      (fun _ => fun a b hab => by linarith) (fun _ => d₁) (fun _ => d₂) (fun _ => h₁)
      (fun _ => h₂) x y hx hy (fun _ => e₁) (fun _ => e₂)
    exact ⟨this.2 (), this.1 ()⟩
  -- the Wardrop property of an explicit flow in an instance with demand `d`
  have wardrop : ∀ t (d : ℝ) (hd : 0 < d) (x : N.Flow), (∀ ip, 0 ≤ x ip) →
      x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = d →
      (∀ p q : Fin 3, 0 < x ⟨(), p⟩ → c t x ⟨(), p⟩ ≤ c t x ⟨(), q⟩) →
      ({ N with d := fun _ => d, d_pos := fun _ => hd } : Inst).IsWardrop (c t) x := by
    intro t d hd x h0 hs hw
    refine ⟨⟨h0, fun i => ?_⟩, fun i p q hp => ?_⟩
    · show ∑ p : Fin 3, x ⟨i, p⟩ = d
      rw [Fin.sum_univ_three]; exact hs
    · exact hw p q hp
  refine ⟨⟨?_, fun d x h => ?_⟩, ⟨?_, fun d x h => ?_⟩⟩
  · -- t = 0: all traffic on the zigzag path, d = 1
    let x : N.Flow := fun ip => if ip.2 = 2 then 1 else 0
    have a0 : x ⟨(), 0⟩ = 0 := by simp [x] <;> decide
    have a1 : x ⟨(), 1⟩ = 0 := by simp [x] <;> decide
    have a2 : x ⟨(), 2⟩ = 1 := by simp [x]
    have hcost : ∀ p : Fin 3, c 0 x ⟨(), p⟩ = 2 := by
      refine hp3 _ ?_ ?_ ?_
      · rw [c0, a0, a2]; norm_num
      · rw [c1, a1, a2]; norm_num
      · rw [c2, a0, a1, a2]; norm_num
    have hpi : π 0 x = 2 := hπ 0 x 2 (fun p => (hcost p).ge) ⟨0, hcost 0⟩
    refine ⟨1, x, one_pos, wardrop 0 1 one_pos x (fun ip => ?_) (by rw [a0, a1, a2]; norm_num)
      (fun p q _ => by rw [hcost p, hcost q]), by rw [hpi]; norm_num⟩
    rcases hall ip with rfl | rfl | rfl <;> simp [a0, a1, a2]
  · let x₀ : N.Flow := fun ip => if ip.2 = 2 then 1 else 0
    have a0 : x₀ ⟨(), 0⟩ = 0 := by simp [x₀] <;> decide
    have a1 : x₀ ⟨(), 1⟩ = 0 := by simp [x₀] <;> decide
    have a2 : x₀ ⟨(), 2⟩ = 1 := by simp [x₀]
    have hcost : ∀ p : Fin 3, c 0 x₀ ⟨(), p⟩ = 2 := by
      refine hp3 _ ?_ ?_ ?_
      · rw [c0, a0, a2]; norm_num
      · rw [c1, a1, a2]; norm_num
      · rw [c2, a0, a1, a2]; norm_num
    have hpi : π 0 x₀ = 2 := hπ 0 x₀ 2 (fun p => (hcost p).ge) ⟨0, hcost 0⟩
    have E0 : Eq 0 1 x₀ := ⟨one_pos, wardrop 0 1 one_pos x₀ (fun ip => by
      rcases hall ip with rfl | rfl | rfl <;> simp [a0, a1, a2]) (by rw [a0, a1, a2]; norm_num)
      (fun p q _ => by rw [hcost p, hcost q]), by rw [hpi]; norm_num⟩
    obtain ⟨hd, hp⟩ := huniq 0 d 1 x x₀ h E0
    exact ⟨hd, hp.trans hpi⟩
  · -- t = 1: the zigzag path is empty, d = 4/3
    let y : N.Flow := fun ip => if ip.2 = 2 then 0 else 2 / 3
    have b0 : y ⟨(), 0⟩ = 2 / 3 := by simp [y] <;> decide
    have b1 : y ⟨(), 1⟩ = 2 / 3 := by simp [y] <;> decide
    have b2 : y ⟨(), 2⟩ = 0 := by simp [y]
    have hpi : π 1 y = 5 / 3 := by
      refine hπ 1 y (5 / 3) (hp3 _ ?_ ?_ ?_) ⟨0, by rw [c0, b0, b2]; norm_num⟩
      · rw [c0, b0, b2]; norm_num
      · rw [c1, b1, b2]; norm_num
      · rw [c2, b0, b1, b2]; norm_num
    refine ⟨4 / 3, y, by norm_num, wardrop 1 (4 / 3) (by norm_num) y (fun ip => ?_)
      (by rw [b0, b1, b2]; norm_num) (fun p q hp => ?_), by rw [hpi]; norm_num⟩
    · rcases hall ip with rfl | rfl | rfl <;> simp [b0, b1, b2] <;> norm_num
    · have hp' : p ≠ 2 := by
        rintro rfl; rw [b2] at hp; exact lt_irrefl 0 hp
      have hcp : c 1 y ⟨(), p⟩ = 5 / 3 := by
        revert hp'
        refine hp3 (fun p => p ≠ 2 → c 1 y ⟨(), p⟩ = 5 / 3) ?_ ?_ ?_ p
        · intro _; rw [c0, b0, b2]; norm_num
        · intro _; rw [c1, b1, b2]; norm_num
        · intro h; exact absurd rfl h
      rw [hcp, ← hpi]
      exact Finset.inf'_le _ (Finset.mem_univ q)
  · let y : N.Flow := fun ip => if ip.2 = 2 then 0 else 2 / 3
    have b0 : y ⟨(), 0⟩ = 2 / 3 := by simp [y] <;> decide
    have b1 : y ⟨(), 1⟩ = 2 / 3 := by simp [y] <;> decide
    have b2 : y ⟨(), 2⟩ = 0 := by simp [y]
    have hpi : π 1 y = 5 / 3 := by
      refine hπ 1 y (5 / 3) (hp3 _ ?_ ?_ ?_) ⟨0, by rw [c0, b0, b2]; norm_num⟩
      · rw [c0, b0, b2]; norm_num
      · rw [c1, b1, b2]; norm_num
      · rw [c2, b0, b1, b2]; norm_num
    have E1 : Eq 1 (4 / 3) y := by
      refine ⟨by norm_num, wardrop 1 (4 / 3) (by norm_num) y (fun ip => ?_)
        (by rw [b0, b1, b2]; norm_num) (fun p q hp => ?_), by rw [hpi]; norm_num⟩
      · rcases hall ip with rfl | rfl | rfl <;> simp [b0, b1, b2] <;> norm_num
      · have hp' : p ≠ 2 := by
          rintro rfl; rw [b2] at hp; exact lt_irrefl 0 hp
        have hcp : c 1 y ⟨(), p⟩ = 5 / 3 := by
          revert hp'
          refine hp3 (fun p => p ≠ 2 → c 1 y ⟨(), p⟩ = 5 / 3) ?_ ?_ ?_ p
          · intro _; rw [c0, b0, b2]; norm_num
          · intro _; rw [c1, b1, b2]; norm_num
          · intro h; exact absurd rfl h
        rw [hcp, ← hpi]
        exact Finset.inf'_le _ (Finset.mem_univ q)
    obtain ⟨hd, hp⟩ := huniq 1 d (4 / 3) x y h E1
    exact ⟨hd, hp.trans hpi⟩
