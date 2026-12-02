-- Prove2me | solution 1 for OpaquePricing.Dominance.Supplement.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:45:51.219391+00:00
-- url     : https://prove2.me/submissions/e32aa78b-2a8c-4817-9002-bb290e0113ec

import Definitions.hex_aa.hex_45.Def_OpaquePricing_Dominance_Supplement_Harmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open OpaquePricing.Dominance.Supplement

namespace A179Opaque

theorem ratio_bound (S M H K A B : ℝ) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hH : 1 ≤ H) (hSK : S ≤ K) (hSM : S ≤ H * M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A + B * S) / (A + B * M) ≤ (A + B * K * H) / (A + B * K) := by
  have hK : 0 ≤ K := hS.trans hSK
  have hH0 : 0 ≤ H := by linarith
  have hdenM : 0 ≤ A + B * M := add_nonneg hA (mul_nonneg hB hM)
  have hdenK : 0 ≤ A + B * K := add_nonneg hA (mul_nonneg hB hK)
  by_cases hzM : A + B * M = 0
  · rw [hzM, div_zero]
    exact div_nonneg (add_nonneg hA (mul_nonneg (mul_nonneg hB hK) hH0)) hdenK
  by_cases hzK : A + B * K = 0
  · have hnum : A + B * S = 0 := by
      apply le_antisymm
      · calc
          A + B * S ≤ A + B * K := add_le_add (le_refl A) (mul_le_mul_of_nonneg_left hSK hB)
          _ = 0 := hzK
      · exact add_nonneg hA (mul_nonneg hB hS)
    simp [hnum, hzK]
  have hpM : 0 < A + B * M := lt_of_le_of_ne hdenM (Ne.symm hzM)
  have hpK : 0 < A + B * K := lt_of_le_of_ne hdenK (Ne.symm hzK)
  apply (div_le_div_iff₀ hpM hpK).mpr
  have hfirst : 0 ≤ M + K * H - S - K := by
    rcases le_total M K with hMK | hKM
    · have ht : 0 ≤ (K - M) * (H - 1) := mul_nonneg (sub_nonneg.mpr hMK)
        (sub_nonneg.mpr hH)
      nlinarith
    · have ht : 0 ≤ K * (H - 1) := mul_nonneg hK (sub_nonneg.mpr hH)
      nlinarith
  have hsecond : 0 ≤ H * M - S := sub_nonneg.mpr hSM
  have h1 : 0 ≤ (A * B) * (M + K * H - S - K) :=
    mul_nonneg (mul_nonneg hA hB) hfirst
  have h2 : 0 ≤ (B ^ 2 * K) * (H * M - S) :=
    mul_nonneg (mul_nonneg (sq_nonneg B) hK) hsecond
  nlinarith

end A179Opaque

theorem solution {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i) (K C1 C2 : ℝ) (hK : ∑ i, x i ≤ K)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
    (C1 + C2 * ∑ i, x i) / (C1 + C2 * weightedMax x) ≤
      (C1 + C2 * K * OpaquePricing.Dominance.Supplement.harmonic N) / (C1 + C2 * K) := by
  classical
  have hM : 0 ≤ weightedMax x := by
    unfold weightedMax maxZero
    apply Finset.le_max'
    simp
  have hMi (i : Fin N) : ((i.val : ℝ) + 1) * x i ≤ weightedMax x := by
    unfold weightedMax maxZero
    apply Finset.le_max'
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hip (i : Fin N) : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have hH : 1 ≤ OpaquePricing.Dominance.Supplement.harmonic N := by
    let i0 : Fin N := ⟨0, by omega⟩
    have hsingle : 1 / ((i0.val : ℝ) + 1) ≤ OpaquePricing.Dominance.Supplement.harmonic N :=
      Finset.single_le_sum (fun i _ => (one_div_nonneg.mpr (hip i).le)) (Finset.mem_univ i0)
    simpa [i0] using hsingle
  have hSM : (∑ i, x i) ≤ OpaquePricing.Dominance.Supplement.harmonic N * weightedMax x := by
    calc
      (∑ i, x i) ≤ ∑ i : Fin N, weightedMax x / ((i.val : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        apply (le_div_iff₀ (hip i)).mpr
        simpa [mul_comm] using hMi i
      _ = OpaquePricing.Dominance.Supplement.harmonic N * weightedMax x := by
        simp [OpaquePricing.Dominance.Supplement.harmonic, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_comm]
  exact A179Opaque.ratio_bound _ _ _ _ _ _ (Finset.sum_nonneg (fun i _ => hx i))
    hM hH hK hSM hC1 hC2

#check solution
#print axioms solution
