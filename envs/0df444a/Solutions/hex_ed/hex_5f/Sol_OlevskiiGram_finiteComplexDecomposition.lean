-- Prove2me | solution 1 for OlevskiiGram.finiteComplexDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:19:03.57092+00:00
-- url     : https://prove2.me/submissions/88de076b-73a0-4843-ba1f-b3f18505b6d2

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
import Theorems.hex_3b.hex_8e.Thm_OlevskiiGram_realBlock_psd_le_one
section
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
namespace OlevskiiGram
private lemma scaled_complex_norm_le_one (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖(((a : ℂ) + (b : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ))‖ ≤ 1 := by
  let z : ℂ := (((a : ℂ) + (b : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ))
  have hnormsq : Complex.normSq z ≤ 1 := by
    dsimp [z]
    rw [Complex.normSq_div, Complex.normSq_add_mul_I, Complex.normSq_ofReal]
    have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := by
      rw [← sq]
      exact Real.sq_sqrt (by norm_num)
    have ha2 : a ^ 2 ≤ 1 := by
      rwa [sq_le_one_iff_abs_le_one]
    have hb2 : b ^ 2 ≤ 1 := by
      rwa [sq_le_one_iff_abs_le_one]
    rw [hsqrt_sq]
    nlinarith
  have hsq : ‖z‖ ^ 2 ≤ 1 := by
    simpa [Complex.sq_norm] using hnormsq
  exact (sq_le_one_iff₀ (norm_nonneg z)).mp hsq
end OlevskiiGram
end
end

set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) :
    HasRealConvexDecomposition (Sum n n) →
    ComplexHermitian G → ComplexLoewnerBetweenZeroAndOne G →
      ∃ (m : ℕ) (_hm : 0 < m) (p : Fin m → ℝ) (ζ : Fin m → n → ℂ),
        (∀ r, 0 ≤ p r) ∧
        (∑ r, p r = 1) ∧
        (∀ r j, ‖ζ r j‖ ≤ 1) ∧
        ∀ j k, G j k = ∑ r, (p r : ℂ) * ζ r j * star (ζ r k) := by
  intro hdecomp hHerm hLoewner
  rcases realBlock_psd_le_one G hHerm hLoewner with ⟨hSym, hBetween⟩
  rcases hdecomp (realBlockMatrix (complexReMatrix G) (complexImMatrix G))
      hSym hBetween with
    ⟨m, hm, p, q, hp, hpsum, hcube, hentry⟩
  let ζ : Fin m → n → ℂ := fun r j =>
    ((q r (Sum.inl j) : ℂ) + (q r (Sum.inr j) : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)
  refine ⟨m, hm, p, ζ, hp, hpsum, ?_, ?_⟩
  · intro r j
    exact scaled_complex_norm_le_one _ _ (hcube r (Sum.inl j)) (hcube r (Sum.inr j))
  · intro j k
    apply Complex.ext
    · have hLL := hentry (Sum.inl j) (Sum.inl k)
      have hRR := hentry (Sum.inr j) (Sum.inr k)
      dsimp [realBlockMatrix, complexReMatrix] at hLL hRR
      simp [ζ]
      have hsqrt_inv_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      ring_nf
      rw [hsqrt_inv_sq]
      ring_nf at hLL hRR ⊢
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      rw [← hLL, ← hRR]
      ring
    · have hIL := hentry (Sum.inr j) (Sum.inl k)
      have hLI := hentry (Sum.inl j) (Sum.inr k)
      dsimp [realBlockMatrix, complexImMatrix] at hIL hLI
      simp [ζ]
      have hsqrt_inv_sq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      ring_nf
      rw [hsqrt_inv_sq]
      ring_nf at hIL hLI ⊢
      rw [Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      rw [← hLI, ← hIL]
      ring
end OlevskiiGram
