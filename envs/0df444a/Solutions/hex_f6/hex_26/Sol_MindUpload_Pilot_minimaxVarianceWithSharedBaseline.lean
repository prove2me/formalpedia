-- Prove2me | solution 1 for MindUpload.Pilot.minimaxVarianceWithSharedBaseline
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T08:24:55.627488+00:00
-- url     : https://prove2.me/submissions/b6174faa-e665-4ae5-8280-5e24c5c57e0e

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

theorem solution {I : Type*} (S : Finset I)
    (hS : S.Nonempty) (b : I → ℝ) (hb : ∀ i ∈ S, 0 < b i)
    (A D B : ℝ) (hA : 0 < A) (hD : 0 < D) (hB : 0 < B)
    (hweights : ∑ i ∈ S, b i = D^2) :
    let m := (A+D)^2 / B
    (∀ (x M : ℝ) (z : I → ℝ), 0 < x → (∀ i ∈ S, 0 < z i) →
      x + (∑ i ∈ S, z i) ≤ B →
      (∀ i ∈ S, A^2/x + b i / z i ≤ M) → m ≤ M) ∧
    (∃ (x : ℝ) (z : I → ℝ), 0 < x ∧ (∀ i ∈ S, 0 < z i) ∧
      x + (∑ i ∈ S, z i) = B ∧ (∀ i ∈ S, A^2/x + b i / z i = m)) := by
  classical
  dsimp only
  constructor
  · -- Lower bound: any feasible allocation has cost at least (A+D)^2/B.
    intro x M z hx hz hsum hle
    set S₁ : ℝ := ∑ i ∈ S, z i with hS₁
    have hS₁pos : 0 < S₁ := by
      obtain ⟨i0, hi0⟩ := hS
      rw [hS₁]
      exact lt_of_lt_of_le (hz i0 hi0)
        (Finset.single_le_sum (f := z) (fun i hi => (hz i hi).le) hi0)
    have hxSB : x + S₁ ≤ B := by
      rw [hS₁]
      exact hsum
    -- Termwise: b i ≤ (M - A^2/x) * z i, from the hypothesis on the cost.
    have hb_le : ∀ i ∈ S, b i ≤ (M - A^2/x) * z i := by
      intro i hi
      have hzi : (0 : ℝ) < z i := hz i hi
      have h1 : b i / z i ≤ M - A^2/x := by
        have := hle i hi
        linarith
      have h2 : b i / z i * z i ≤ (M - A^2/x) * z i :=
        mul_le_mul_of_nonneg_right h1 hzi.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hzi)] at h2
    have hsum_le : ∑ i ∈ S, b i ≤ ∑ i ∈ S, (M - A^2/x) * z i :=
      Finset.sum_le_sum hb_le
    have hfac : ∑ i ∈ S, (M - A^2/x) * z i = (M - A^2/x) * S₁ := by
      rw [hS₁]
      exact (Finset.mul_sum S z (M - A^2/x)).symm
    have hD2le : D^2 ≤ (M - A^2/x) * S₁ := by
      rw [← hweights]
      calc ∑ i ∈ S, b i ≤ ∑ i ∈ S, (M - A^2/x) * z i := hsum_le
        _ = (M - A^2/x) * S₁ := hfac
    -- Divide by S₁ > 0.
    have hMlower : A^2/x + D^2/S₁ ≤ M := by
      have h1 : D^2 / S₁ ≤ M - A^2/x := by
        rw [div_le_iff₀ hS₁pos]
        linarith
      linarith
    -- The quadratic (Cauchy–Schwarz / Titu) inequality.
    have hkey : (A+D)^2/(x+S₁) ≤ A^2/x + D^2/S₁ := by
      have hxS : (0 : ℝ) < x + S₁ := by linarith
      have hxne : x ≠ 0 := ne_of_gt hx
      have hSne : S₁ ≠ 0 := ne_of_gt hS₁pos
      have hxSne : x + S₁ ≠ 0 := ne_of_gt hxS
      have hid : A^2/x + D^2/S₁ - (A+D)^2/(x+S₁)
          = (A*S₁ - D*x)^2/(x*S₁*(x+S₁)) := by
        field_simp
        ring
      have hnn : 0 ≤ (A*S₁ - D*x)^2/(x*S₁*(x+S₁)) :=
        div_nonneg (sq_nonneg _) (by
          have hden : (0 : ℝ) < x * S₁ * (x + S₁) := by
            have h1 : (0 : ℝ) < x * S₁ := mul_pos hx hS₁pos
            exact mul_pos h1 hxS
          exact hden.le)
      linarith
    -- Monotonicity in the denominator: x + S₁ ≤ B.
    have hfinal : (A+D)^2/B ≤ (A+D)^2/(x+S₁) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hxSB
    linarith
  · -- Attainment: explicit optimal allocation.
    refine ⟨A*B/(A+D), fun i => b i * B / (D*(A+D)), ?_, ?_, ?_, ?_⟩
    · exact div_pos (mul_pos hA hB) (by linarith)
    · intro i hi
      exact div_pos (mul_pos (hb i hi) hB) (mul_pos hD (by linarith))
    · have hDne : D ≠ 0 := ne_of_gt hD
      have hADne : A + D ≠ 0 := by linarith
      have hsum2 : ∑ i ∈ S, b i * B / (D*(A+D)) = B*D/(A+D) := by
        calc ∑ i ∈ S, b i * B / (D*(A+D))
            = ∑ i ∈ S, b i * (B/(D*(A+D))) :=
              Finset.sum_congr rfl (fun i _ => by ring)
          _ = (∑ i ∈ S, b i) * (B/(D*(A+D))) :=
              (Finset.sum_mul S b (B/(D*(A+D)))).symm
          _ = D^2 * (B/(D*(A+D))) := by rw [hweights]
          _ = B*D/(A+D) := by
              field_simp
      rw [hsum2]
      field_simp
    · intro i hi
      have hbi : b i ≠ 0 := ne_of_gt (hb i hi)
      have hAne : A ≠ 0 := ne_of_gt hA
      have hBne : B ≠ 0 := ne_of_gt hB
      have hDne : D ≠ 0 := ne_of_gt hD
      have hADne : A + D ≠ 0 := by linarith
      field_simp
