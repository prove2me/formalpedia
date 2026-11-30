-- Prove2me | solution 1 for AbelianCayleySC.Subexp.proposition_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:23:00.531849+00:00
-- url     : https://prove2.me/submissions/55c4482c-9ad3-4270-8b93-f5d7fa96174d

import Definitions.hex_e2.hex_6d.Def_AbelianCayleySC_Subexp_Cayley
import Definitions.hex_0c.hex_9c.Def_AbelianCayleySC_Subexp_RegularGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_bd.hex_d7.Thm_AbelianCayleySC_Subexp_lemma_4_5


open Finset
namespace AbelianCayleySC.Subexp

/-- **Proposition 4.3** (p.10). For integers `b ≥ 2`, `T ≥ 0` and every character `χ`,
`β(χ) ≤ (b/4) ∑_{j=0}^{T} b^{−j} λ(b^j χ) + β(b^{T+1} χ)/b^{T+1}`; `b^j χ` is `χ ^ (b ^ j)`. -/
theorem _root_.solution {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS : IsSymmetricSet S) (b T : ℕ) (hb : 2 ≤ b) (χ : AddChar Γ ℂ) :
    charBeta S χ ≤
      (b : ℝ) / 4 * ∑ j ∈ range (T + 1), ((b : ℝ) ^ j)⁻¹ * charLam S (χ ^ (b ^ j)) +
        charBeta S (χ ^ (b ^ (T + 1))) / (b : ℝ) ^ (T + 1) := by
  classical
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  induction T with
  | zero =>
    simpa [Finset.sum_range_succ] using lemma_4_5 S hS b hb χ
  | succ T ih =>
    have h := lemma_4_5 S hS b hb (χ ^ (b ^ (T+1)))
    have hpow : (χ ^ (b ^ (T+1))) ^ b = χ ^ (b ^ (T+1+1)) := by
      rw [← pow_mul, pow_succ b (T+1)]
    rw [hpow] at h
    have hTail :
        charBeta S (χ ^ (b ^ (T+1))) / (b : ℝ) ^ (T+1) ≤
        (b : ℝ)/4 * ((b : ℝ) ^ (T+1))⁻¹ * charLam S (χ ^ (b ^ (T+1))) +
          charBeta S (χ ^ (b ^ (T+1+1))) / (b : ℝ) ^ (T+1+1) := by
      have hD : (b : ℝ) ^ (T+1) ≠ 0 := (pow_pos hb' _).ne'
      have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (pow_nonneg hb'.le (T+1)))
      calc
        _ = ((b : ℝ) ^ (T+1))⁻¹ * charBeta S (χ ^ (b ^ (T+1))) := by ring
        _ ≤ _ := hm
        _ = _ := by
          rw [pow_succ (b : ℝ) (T+1)]
          field_simp [hb'.ne', hD] <;> ring
    rw [Finset.sum_range_succ, mul_add]
    linarith only [ih, hTail]


end AbelianCayleySC.Subexp
