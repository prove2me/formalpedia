-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P17.finite_packaged_comparison
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:56:14.671075+00:00
-- url     : https://prove2.me/submissions/25ad572c-0381-467d-bf0f-9d465cf2709e

import Definitions.hex_4d.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P17
import Mathlib.Tactic

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P17

open Filter MeasureTheory

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

/-- PDF p.4, comparison following Eq.(12): compare the two BOUNDS, for qubits. -/
theorem _root_.solution (N k : ℕ) (hk : 4 ≤ k) (hNk : 2*k ≤ N) :
    packagedLower N k < binomialBound 2 N k  := by
  unfold packagedLower binomialBound
  have e3 : 2 ^ 2 + N - 1 = N + 3 := by omega
  rw [e3]
  have hkN : k ≤ N := by omega
  have hc : (N.choose k : ℝ) / ((N+3).choose k : ℝ)
      = (((N:ℝ)-k+1)*((N:ℝ)-k+2)*((N:ℝ)-k+3)) / (((N:ℝ)+1)*((N:ℝ)+2)*((N:ℝ)+3)) := by
    have h1 : ∀ M, k ≤ M → (M.choose k) * (M+1) = ((M+1).choose k) * (M+1-k) := fun M _ =>
      Nat.choose_mul_succ_eq M k
    have a1 := h1 N hkN
    have a2 := h1 (N+1) (by omega)
    have a3 := h1 (N+2) (by omega)
    have b1 : ((N.choose k : ℝ)) * (N+1) = ((N+1).choose k : ℝ) * ((N:ℝ)+1-k) := by
      have := congrArg (fun x : ℕ => (x:ℝ)) a1
      simp only [Nat.cast_mul] at this
      rw [Nat.cast_sub (by omega)] at this; push_cast at this ⊢; linarith
    have b2 : (((N+1).choose k : ℝ)) * (N+2) = ((N+2).choose k : ℝ) * ((N:ℝ)+2-k) := by
      have := congrArg (fun x : ℕ => (x:ℝ)) a2
      simp only [Nat.cast_mul] at this
      rw [Nat.cast_sub (by omega)] at this; push_cast at this ⊢; ring_nf at this ⊢; linarith
    have b3 : (((N+2).choose k : ℝ)) * (N+3) = ((N+3).choose k : ℝ) * ((N:ℝ)+3-k) := by
      have := congrArg (fun x : ℕ => (x:ℝ)) a3
      simp only [Nat.cast_mul] at this
      rw [Nat.cast_sub (by omega)] at this; push_cast at this ⊢; ring_nf at this ⊢; linarith
    have hp : (0:ℝ) < ((N+3).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    rw [div_eq_div_iff hp.ne' (by positivity)]
    linear_combination ((N:ℝ)+2)*((N:ℝ)+3) * b1 + ((N:ℝ)+1-k)*((N:ℝ)+3) * b2 + ((N:ℝ)+1-k)*((N:ℝ)+2-k) * b3
  rw [hc]
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkr : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hkN2 : 2*(k:ℝ) ≤ N := by exact_mod_cast hNk
  set x : ℝ := (k:ℝ)/N with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1/2 := by rw [hx, div_le_iff₀ hNr]; linarith
  have eb : 1 - 3 * (k : ℝ) / (4 * N) = 1 - 3*x/4 := by rw [hx]; field_simp
  rw [eb]
  have hb0 : 0 ≤ 1 - 3*x/4 := by linarith
  have hb1 : 1 - 3*x/4 ≤ 1 := by linarith
  rcases eq_or_lt_of_le hk with h4 | h5
  · subst h4
    have hN8 : (8:ℝ) ≤ N := by push_cast at hkN2; linarith
    have e : 1 - 3*x/4 = ((N:ℝ)-3)/N := by rw [hx]; push_cast; field_simp
    rw [e, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    obtain ⟨y, hy, hy2⟩ : ∃ y : ℝ, 0 ≤ y ∧ (N:ℝ) = y + 8 := ⟨(N:ℝ)-8, by linarith, by ring⟩
    rw [hy2, ← sub_pos]
    ring_nf
    positivity
  · have h5' : 5 ≤ k := h5
    have s1 : (1 - 3*x/4)^k ≤ (1 - 3*x/4)^5 := pow_le_pow_of_le_one hb0 hb1 h5'
    have s2 : (1 - 3*x/4)^5 < (1-x)^3 ∨ x = 0 := by
      rcases eq_or_lt_of_le hx0 with h | h
      · exact Or.inr h.symm
      left
      have : 0 < (1-x)^3 - (1 - 3*x/4)^5 := by
        have e : (1-x)^3 - (1 - 3*x/4)^5 = x * (3/4 - 21/8*x + 103/32*x^2*1 - 405/256*x^3 + 243/1024*x^4) := by ring
        rw [e]
        apply mul_pos h
        nlinarith [sq_nonneg (x - 0.36), mul_nonneg hx0 (sq_nonneg (x-0.5)), pow_nonneg hx0 3, pow_nonneg hx0 4, sq_nonneg (x^2 - 0.25)]
      linarith
    have xpos : 0 < x := by rw [hx]; positivity
    have s2' : (1 - 3*x/4)^5 < (1-x)^3 := s2.resolve_right xpos.ne'
    refine lt_of_le_of_lt s1 (lt_of_lt_of_le s2' ?_)
    have e : 1 - x = ((N:ℝ)-k)/N := by rw [hx]; field_simp
    rw [e, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have f : ∀ j : ℝ, 0 ≤ j → ((N:ℝ)-k) * (N+j) ≤ ((N:ℝ)-k+j) * N := by
      intro j hj; nlinarith
    have hNk0 : (0:ℝ) ≤ (N:ℝ)-k := by linarith
    have m := mul_le_mul (mul_le_mul (f 1 (by norm_num)) (f 2 (by norm_num)) (by positivity) (by positivity))
      (f 3 (by norm_num)) (by positivity) (by positivity)
    calc ((N:ℝ)-k)^3 * (((N:ℝ)+1)*((N:ℝ)+2)*((N:ℝ)+3))
        = (((N:ℝ)-k) * (N+1)) * (((N:ℝ)-k) * (N+2)) * (((N:ℝ)-k) * (N+3)) := by ring
      _ ≤ _ := m
      _ = _ := by ring


end QAlgorithms.Papers.Independent.Extend50.P17

end

