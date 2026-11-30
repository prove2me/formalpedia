-- Prove2me | solution 1 for Auto.aux_reduction_partial_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:53:12.803887+00:00
-- url     : https://prove2.me/submissions/85f5764e-b038-4b51-a8b3-acca8c3a5f08

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_cd.hex_ef.Thm_Auto_aux_reduction_CincreaseDataGaussianExpansion_nonneg
public import Theorems.hex_94.hex_c7.Thm_Auto_aux_reductionGaussianTerm_memW0
public import Theorems.hex_2c.hex_f7.Thm_Auto_aux_reductionGaussianTerm_nonneg
public import Theorems.hex_4c.hex_57.Thm_Auto_aux_reductionDecay_sum_rpow
public import Theorems.hex_69.hex_a7.Thm_Auto_aux_reductionDecay_summable
public import Theorems.hex_aa.hex_71.Thm_Auto_aux_reduction_per_term_bound
public import Theorems.hex_9d.hex_b0.Thm_Auto_aux_C_inductPositiveTermsTheorem_pos
public import Theorems.hex_df.hex_13.Thm_Auto_aux_kernelSequenceSeminorm_finset_sum_le
public import Theorems.hex_d4.hex_a9.Thm_Auto_positivityM_memW0
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A
public import Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h) (N : ℕ) :
    kernelSequenceSeminorm n 2 (by omega) hn
      (fun j => tensorSquareExtension 2 (by omega) (Fin.last 1)
        (fun x => ∑ r ∈ Finset.range N, aux_reductionGaussianTerm D h w r j x)
        (reductionSigma D h j)) ≤
      ENNReal.ofReal (C_increaseDataReduction * Real.rpow 2 (-((h : ℝ) / 4))) := by
  classical
  let q : ℝ := 2 - (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1)
  let B : ℝ := C_inductPositiveTermsTheorem * C_increaseDataGaussianExpansion *
    C_increaseDataBracketDominationCard * 16
  let W : (Fin 2 → ℕ) → ℝ := fun m => gaussianExpansionWeight m *
    Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q
  let P : ℕ → KernelSequence 2 := fun r j =>
    tensorSquareExtension 2 (by omega) (Fin.last 1) (aux_reductionGaussianTerm D h w r j)
      (reductionSigma D h j)
  have hq0 : 0 ≤ q := by
    have hindex : (2 : ℤ) - (n : ℤ) + 1 ≤ 1 := by omega
    have hpow : (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1) ≤ 2 := by
      calc
        (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1) ≤ (2 : ℝ) ^ (1 : ℤ) :=
          zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hindex
        _ = 2 := by norm_num
    dsimp [q]
    linarith
  have hq : q ≤ 2 := by
    dsimp [q]
    have hpow : 0 ≤ (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1) := by positivity
    linarith
  have hphi (j : ℤ) : MemW0 (reductionSigma D h j) := by
    simpa [reductionSigma] using squareRootGaussianDifference_memW0
      (smul_mem_A D.a_spaced (by positivity)) j
  have hP (r : ℕ) : MemKernelSequence 2 (P r) := by
    intro j
    dsimp [P]
    exact positivityM_memW0 n 2 (by omega) hn (Fin.last 1)
      (aux_reductionGaussianTerm D h w r j) (aux_reductionGaussianTerm_memW0 D h w r j)
      (aux_reductionGaussianTerm_nonneg D h w r j) (reductionSigma D h j) (hphi j)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg aux_C_inductPositiveTermsTheorem_pos.le
          aux_reduction_CincreaseDataGaussianExpansion_nonneg)
        (by positivity))
      (by norm_num)
  have hW (m : Fin 2 → ℕ) : 0 ≤ W m := by
    dsimp [W]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by positivity) _)
  have hsum : Summable W := aux_reductionDecay_summable h hq0 hq
  have hsumEnum : Summable (W ∘ aux_reductionFinTwoNatEnum) :=
    aux_reductionFinTwoNatEnum.summable_iff.mpr hsum
  have hterm (r : ℕ) :
      kernelSequenceSeminorm n 2 (by omega) hn (P r) ≤
        ENNReal.ofReal (B * Real.rpow 2 (-((h : ℝ) / 3)) * W (aux_reductionFinTwoNatEnum r)) := by
    dsimp only [P]
    have hRhs :
        C_inductPositiveTermsTheorem * C_increaseDataGaussianExpansion *
          C_increaseDataBracketDominationCard * 16 *
          Real.rpow 2 (-((h : ℝ) / 3)) *
          (gaussianExpansionWeight (aux_reductionFinTwoNatEnum r) *
            Real.rpow ((h : ℝ) + 1 + ((aux_reductionFinTwoNatEnum r) 0 : ℝ) +
              ((aux_reductionFinTwoNatEnum r) 1 : ℝ))
              (2 - (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1))) =
          B * Real.rpow 2 (-((h : ℝ) / 3)) * W (aux_reductionFinTwoNatEnum r) := by
      dsimp only [B, W, q]
    rw [← hRhs]
    exact aux_reduction_per_term_bound hn D h w r
  have hrewrite :
      (fun j => tensorSquareExtension 2 (by omega) (Fin.last 1)
        (fun x => ∑ r ∈ Finset.range N, aux_reductionGaussianTerm D h w r j x)
        (reductionSigma D h j)) =
      fun j y => ∑ r ∈ Finset.range N, P r j y := by
    funext j y
    unfold P tensorSquareExtension
    rw [Finset.sum_mul]
  have hpref : (∑ r ∈ Finset.range N, (W ∘ aux_reductionFinTwoNatEnum) r) ≤
      ∑' m : Fin 2 → ℕ, W m := by
    calc
      (∑ r ∈ Finset.range N, (W ∘ aux_reductionFinTwoNatEnum) r) ≤
          ∑' r : ℕ, (W ∘ aux_reductionFinTwoNatEnum) r :=
        hsumEnum.sum_le_tsum _ (fun r _ => by
          dsimp only [Function.comp_apply]
          exact hW _)
      _ = ∑' m : Fin 2 → ℕ, W m := aux_reductionFinTwoNatEnum.tsum_eq W
  rw [hrewrite]
  calc
    kernelSequenceSeminorm n 2 (by omega) hn
        (fun j y => ∑ r ∈ Finset.range N, P r j y) ≤
        ∑ r ∈ Finset.range N, kernelSequenceSeminorm n 2 (by omega) hn (P r) :=
      aux_kernelSequenceSeminorm_finset_sum_le (n := n) (k := 2) (by omega) hn
        (Finset.range N) P (fun r _ => hP r)
    _ ≤ ∑ r ∈ Finset.range N,
        ENNReal.ofReal (B * Real.rpow 2 (-((h : ℝ) / 3)) * W (aux_reductionFinTwoNatEnum r)) := by
      apply Finset.sum_le_sum
      intro r _
      exact hterm r
    _ = ENNReal.ofReal (∑ r ∈ Finset.range N,
        B * Real.rpow 2 (-((h : ℝ) / 3)) * W (aux_reductionFinTwoNatEnum r)) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro r _
      exact mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (by norm_num) _)) (hW _)
    _ ≤ ENNReal.ofReal
        (B * (Real.rpow 2 (-((h : ℝ) / 3)) * ∑' m : Fin 2 → ℕ, W m)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        (∑ r ∈ Finset.range N,
          B * Real.rpow 2 (-((h : ℝ) / 3)) * W (aux_reductionFinTwoNatEnum r)) =
            (B * Real.rpow 2 (-((h : ℝ) / 3))) *
              (∑ r ∈ Finset.range N, W (aux_reductionFinTwoNatEnum r)) := by
              rw [Finset.mul_sum]
        _ ≤ (B * Real.rpow 2 (-((h : ℝ) / 3))) * (∑' m : Fin 2 → ℕ, W m) :=
          mul_le_mul_of_nonneg_left (by
            simpa only [Function.comp_apply] using hpref)
            (mul_nonneg hB (Real.rpow_nonneg (by norm_num) _))
        _ = B * (Real.rpow 2 (-((h : ℝ) / 3)) * ∑' m : Fin 2 → ℕ, W m) := by ring
    _ ≤ ENNReal.ofReal
        (B * ((2 : ℝ) ^ (18 : ℕ) * Real.rpow 2 (-((h : ℝ) / 4)))) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (aux_reductionDecay_sum_rpow h hq) hB
    _ = ENNReal.ofReal (C_increaseDataReduction * Real.rpow 2 (-((h : ℝ) / 4))) := by
      unfold B C_increaseDataReduction
      norm_num
      ring_nf
end Auto
