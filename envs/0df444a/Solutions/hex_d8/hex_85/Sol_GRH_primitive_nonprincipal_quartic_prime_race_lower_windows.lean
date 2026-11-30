-- Prove2me | solution 1 for GRH.primitive_nonprincipal_quartic_prime_race_lower_windows
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T21:52:43.787446+00:00
-- url     : https://prove2.me/submissions/e374c384-f8b9-4b2b-97ea-298d04d9b66d

import Theorems.hex_4c.hex_94.Thm_GRH_nonprincipal_rotated_finite_prime_race_bound_of_zero_bound
import Theorems.hex_67.hex_94.Thm_GRH_primitive_nonprincipal_exceptional_residue_class_race_windows
import Mathlib
open Finset ArithmeticFunction

private lemma projected_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1)
    (S : Finset ℕ) (v : ℕ → ℝ) (t : ℝ) :
    (∑ p ∈ S, v p*(χ (p:ZMod q)).re) =
      ∑ a : ZMod q, (χ a).re*((∑ p ∈ S, if a=(p:ZMod q) then v p else 0)-t) := by
  classical
  have hz : (∑ a : ZMod q, (χ a).re) = 0 := by
    simpa only [Complex.re_sum,Complex.zero_re] using congrArg Complex.re (MulChar.sum_eq_zero_of_ne_one hn)
  simp_rw [mul_sub]
  rw [sum_sub_distrib,←sum_mul,hz,zero_mul,sub_zero]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp [mul_ite,mul_comm]

theorem solution :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ < (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4;
          -(C*(k:ℝ)^θ) ≤ ∑ p ∈ range (k^4+1) with p.Prime,
            Real.log p*(χ (p:ZMod q)).re*((k:ℝ)/(max k p:ℕ)-(k:ℝ)/(k^4:ℕ)) := by
  intro q _ χ hp hn θ hθ hr
  by_cases h : θ ≤ 5/8 ∨ ∃ z : ℂ, χ.LFunction z = 0 ∧ θ < z.re
  · obtain ⟨δ,C,hδ,hC,g⟩ := GRH.primitive_nonprincipal_exceptional_residue_class_race_windows
      q χ hp hn θ hθ hr h
    refine ⟨δ,C,hδ,hC,?_⟩
    intro K₀
    obtain ⟨K,hK,hK1,win⟩ := g K₀
    refine ⟨K,hK,hK1,?_⟩
    intro j hj hpad
    let k := j^4
    let S := (range (k^4+1)).filter Nat.Prime
    let w := fun p : ℕ => Real.log p*((k:ℝ)/(max k p:ℕ)-(k:ℝ)/(k^4:ℕ))
    let U := ∑ p ∈ S, if IsUnit (p:ZMod q) then w p else 0
    have l := win j hj hpad
    change -(C*(k:ℝ)^θ) ≤ ∑ a : ZMod q, (χ a).re *
      ((∑ p ∈ S, if a = (p:ZMod q) then w p else 0)-U/(q.totient:ℝ)) at l
    rw [←projected_mass χ hn S w] at l
    change -(C*(k:ℝ)^θ) ≤ ∑ p ∈ S, _
    apply l.trans_eq
    apply sum_congr rfl
    intro p _
    dsimp only [w]
    ring
  · have hβ : 5/8 < θ := lt_of_not_ge (fun e => h (Or.inl e))
    have hz (z : ℂ) (z0 : χ.LFunction z = 0) : z.re ≤ θ := by
      by_contra! hh
      exact h (Or.inr ⟨z,z0,hh⟩)
    obtain ⟨D,hD,bound⟩ := GRH.nonprincipal_rotated_finite_prime_race_bound_of_zero_bound
      q χ hn θ hβ (by linarith) hz
    refine ⟨1,D,by norm_num,hD,?_⟩
    intro K₀
    refine ⟨max K₀ 2,le_max_left _ _,(by omega),?_⟩
    intro j hj _
    have hj2 : 2 ≤ j := (le_max_right _ _).trans hj
    have hk : 2 ≤ j^4 := le_trans hj2 (Nat.le_self_pow (by decide) j)
    have hM : j^4 ≤ (j^4)^4 := Nat.le_self_pow (by decide) _
    have z := bound 1 (by simp) (j^4) ((j^4)^4) hk hM
    simpa only [one_mul] using (abs_le.mp z).1
