-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_parallel_price_pass_through
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:34:58.98955+00:00
-- url     : https://prove2.me/submissions/cf882ce4-9993-489f-a391-723abc3f5fe1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution {E : Type} [Fintype E] [Nonempty E] (D : ℝ)
    (hD : 0 < D) (t : E → ℝ → ℝ) (ht : ∀ e, Monotone (t e)) (g : E → ℝ) :
    let N : Inst := { I := Unit, P := fun _ => E, d := fun _ => D, d_pos := fun _ => hD }
    ∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow),
      x₁ ∈ N.WE1 (fun x ip => t ip.2 (x ip)) (fun ip => g ip.2) l₁ →
      x₂ ∈ N.WE1 (fun x ip => t ip.2 (x ip)) (fun ip => g ip.2) l₂ →
      ∀ p q : E, 0 < x₁ ⟨(), p⟩ → 0 < x₂ ⟨(), q⟩ →
        (∃ r : E, 0 < x₁ ⟨(), r⟩ ∧
          (t q (x₂ ⟨(), q⟩) + l₂ * g q) - (t p (x₁ ⟨(), p⟩) + l₁ * g p) ≤ (l₂ - l₁) * g r) ∧
        (∃ r : E, 0 < x₂ ⟨(), r⟩ ∧
          (l₂ - l₁) * g r ≤ (t q (x₂ ⟨(), q⟩) + l₂ * g q) - (t p (x₁ ⟨(), p⟩) + l₁ * g p)) := by
  intro N l₁ l₂ x₁ x₂ hx₁ hx₂ p q hp hq
  have hc : ∀ (l : ℝ) (x : N.Flow) (r : E),
      Inst.pricedCost (fun x ip => t ip.2 (x ip)) (N.single (fun ip => g ip.2)) (fun _ => l) x
        ⟨(), r⟩ = t r (x ⟨(), r⟩) + l * g r := by
    intro l x r
    simp [Inst.pricedCost, Inst.single]
  have W₁ : ∀ r s : E, 0 < x₁ ⟨(), r⟩ → t r (x₁ ⟨(), r⟩) + l₁ * g r ≤ t s (x₁ ⟨(), s⟩) + l₁ * g s :=
    fun r s hr => by have := hx₁.2 () r s hr; rwa [hc, hc] at this
  have W₂ : ∀ r s : E, 0 < x₂ ⟨(), r⟩ → t r (x₂ ⟨(), r⟩) + l₂ * g r ≤ t s (x₂ ⟨(), s⟩) + l₂ * g s :=
    fun r s hr => by have := hx₂.2 () r s hr; rwa [hc, hc] at this
  have s1 : ∑ r : E, x₁ ⟨(), r⟩ = D := hx₁.1.2 ()
  have s2 : ∑ r : E, x₂ ⟨(), r⟩ = D := hx₂.1.2 ()
  set π₁ := t p (x₁ ⟨(), p⟩) + l₁ * g p with hπ₁
  set π₂ := t q (x₂ ⟨(), q⟩) + l₂ * g q with hπ₂
  constructor
  · by_contra hcon
    push Not at hcon
    -- every edge used by x₁ carries strictly more flow under x₂
    have hge : ∀ r : E, x₁ ⟨(), r⟩ ≤ x₂ ⟨(), r⟩ := by
      intro r
      rcases (hx₁.1.1 ⟨(), r⟩).lt_or_eq with hr | hr
      · have h1 := hcon r hr
        have a := W₁ r p hr     -- c₁_r ≤ π₁
        have b := W₁ p r hp     -- π₁ ≤ c₁_r
        have c := W₂ q r hq     -- π₂ ≤ c₂_r
        have h2 : t r (x₁ ⟨(), r⟩) < t r (x₂ ⟨(), r⟩) := by nlinarith
        by_contra hh
        push Not at hh
        have := ht r hh.le
        linarith
      · rw [← hr]; exact hx₂.1.1 _
    have hlt : x₁ ⟨(), p⟩ < x₂ ⟨(), p⟩ := by
      have h1 := hcon p hp
      have c := W₂ q p hq
      have h2 : t p (x₁ ⟨(), p⟩) < t p (x₂ ⟨(), p⟩) := by nlinarith
      by_contra hh
      push Not at hh
      have := ht p hh
      linarith
    have := Finset.sum_lt_sum (s := Finset.univ) (fun r _ => hge r) ⟨p, Finset.mem_univ _, hlt⟩
    linarith
  · by_contra hcon
    push Not at hcon
    have hle : ∀ r : E, x₂ ⟨(), r⟩ ≤ x₁ ⟨(), r⟩ := by
      intro r
      rcases (hx₂.1.1 ⟨(), r⟩).lt_or_eq with hr | hr
      · have h1 := hcon r hr
        have a := W₂ r q hr     -- c₂_r ≤ π₂
        have b := W₁ p r hp     -- π₁ ≤ c₁_r
        have h2 : t r (x₂ ⟨(), r⟩) < t r (x₁ ⟨(), r⟩) := by nlinarith
        by_contra hh
        push Not at hh
        have := ht r hh.le
        linarith
      · rw [← hr]; exact hx₁.1.1 _
    have hlt : x₂ ⟨(), q⟩ < x₁ ⟨(), q⟩ := by
      have h1 := hcon q hq
      have b := W₁ p q hp
      have h2 : t q (x₂ ⟨(), q⟩) < t q (x₁ ⟨(), q⟩) := by nlinarith
      by_contra hh
      push Not at hh
      have := ht q hh
      linarith
    have := Finset.sum_lt_sum (s := Finset.univ) (fun r _ => hle r) ⟨q, Finset.mem_univ _, hlt⟩
    linarith
