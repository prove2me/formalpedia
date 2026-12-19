-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_parallel_equilibrium_cost_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:29:36.460363+00:00
-- url     : https://prove2.me/submissions/065f8cd4-73a1-4194-8700-ece419b83d28

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution {E : Type} [Fintype E] [Nonempty E] (D : ℝ)
    (hD : 0 < D) (t : E → ℝ → ℝ) (ht : ∀ e, Monotone (t e)) (g : E → ℝ) (hg : ∀ e, 0 ≤ g e) :
    let N : Inst := { I := Unit, P := fun _ => E, d := fun _ => D, d_pos := fun _ => hD }
    ∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow), l₁ ≤ l₂ →
      x₁ ∈ N.WE1 (fun x ip => t ip.2 (x ip)) (fun ip => g ip.2) l₁ →
      x₂ ∈ N.WE1 (fun x ip => t ip.2 (x ip)) (fun ip => g ip.2) l₂ →
      ∀ p q : E, 0 < x₁ ⟨(), p⟩ → 0 < x₂ ⟨(), q⟩ →
        t p (x₁ ⟨(), p⟩) + l₁ * g p ≤ t q (x₂ ⟨(), q⟩) + l₂ * g q := by
  intro N l₁ l₂ x₁ x₂ hl hx₁ hx₂ p q hp hq
  have hc : ∀ (l : ℝ) (x : N.Flow) (r : E),
      Inst.pricedCost (fun x ip => t ip.2 (x ip)) (N.single (fun ip => g ip.2)) (fun _ => l) x
        ⟨(), r⟩ = t r (x ⟨(), r⟩) + l * g r := by
    intro l x r
    simp [Inst.pricedCost, Inst.single]
  by_contra hcon
  push Not at hcon
  have hle : ∀ r : E, x₂ ⟨(), r⟩ ≤ x₁ ⟨(), r⟩ := by
    intro r
    rcases (hx₂.1.1 ⟨(), r⟩).lt_or_eq with hr | hr
    · have a := hx₂.2 () r q hr
      have b := hx₁.2 () p r hp
      rw [hc, hc] at a; rw [hc, hc] at b
      have hgr := hg r
      have h1 : t r (x₂ ⟨(), r⟩) < t r (x₁ ⟨(), r⟩) := by nlinarith
      by_contra hh
      push Not at hh
      have := ht r hh.le
      linarith
    · rw [← hr]; exact hx₁.1.1 _
  have hlt : x₂ ⟨(), q⟩ < x₁ ⟨(), q⟩ := by
    have b := hx₁.2 () p q hp
    rw [hc, hc] at b
    have hgq := hg q
    have h1 : t q (x₂ ⟨(), q⟩) < t q (x₁ ⟨(), q⟩) := by nlinarith
    by_contra hh
    push Not at hh
    have := ht q hh
    linarith
  have s1 : ∑ r : E, x₁ ⟨(), r⟩ = D := hx₁.1.2 ()
  have s2 : ∑ r : E, x₂ ⟨(), r⟩ = D := hx₂.1.2 ()
  have := Finset.sum_lt_sum (s := Finset.univ) (fun r _ => hle r) ⟨q, Finset.mem_univ _, hlt⟩
  linarith
