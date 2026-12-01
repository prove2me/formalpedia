-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.beta_eq
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:55:33.16712+00:00
-- url     : https://prove2.me/submissions/5fa886c6-6629-4891-87b8-2899a17a9323

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula



theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m)
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    (hb0 : (b 0 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1)
    (hb1 : (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (if m % 4 = 1 then (1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2 else AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) :
    f.beta m = (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) +
      ((if m % 4 = 1 then (f.b - 1) / 2 else f.b / 2 : ℤ) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := by
  have hd := hf
  simp only [BinaryQuadForm.disc, quadDisc] at hd
  unfold BinaryQuadForm.beta quadSqrtD
  rw [hb1]
  split_ifs with h
  · rw [if_pos h] at hd
    -- b is odd
    have hodd : f.b % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one f.b with h0 | h1
      · exfalso
        obtain ⟨k, hk⟩ : ∃ k, f.b = 2 * k := ⟨f.b / 2, by omega⟩
        rw [hk] at hd
        have : m = 4 * (k ^ 2 - f.a * f.c) := by linear_combination -hd
        omega
      · exact h1
    obtain ⟨k, hk⟩ : ∃ k, f.b = 2 * k + 1 := ⟨f.b / 2, by omega⟩
    have hq : (f.b - 1) / 2 = k := by omega
    rw [hq, hk]
    push_cast
    field_simp
    ring
  · rw [if_neg h] at hd
    obtain ⟨k, hk⟩ : ∃ k, f.b = 2 * k := by
      refine ⟨f.b / 2, ?_⟩
      have : (f.b ^ 2 - 4 * f.a * f.c) % 2 = 0 := by rw [hd]; omega
      rcases Int.emod_two_eq_zero_or_one f.b with h0 | h1
      · omega
      · exfalso
        obtain ⟨j, hj⟩ : ∃ j, f.b = 2 * j + 1 := ⟨f.b / 2, by omega⟩
        rw [hj] at this
        have : (2 * j + 1) ^ 2 - 4 * f.a * f.c = 2 * (2 * j ^ 2 + 2 * j - 2 * f.a * f.c) + 1 := by ring
        omega
    have hq : f.b / 2 = k := by omega
    rw [hq, hk]
    push_cast
    field_simp
    ring

