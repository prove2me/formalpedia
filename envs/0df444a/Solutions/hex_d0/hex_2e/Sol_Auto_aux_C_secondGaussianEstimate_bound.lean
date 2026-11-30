-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:37:29.691888+00:00
-- url     : https://prove2.me/submissions/c502605e-c44a-4a64-98b8-06b49dc4c4ab

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9e.hex_7e.Thm_Auto_aux_nat_le_two_pow
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_16.hex_65.Thm_Auto_constantGaussianBumpEstimate
public import Theorems.hex_4d.hex_17.Thm_Auto_aux_C_faaDiBruno_nonneg
public import Theorems.hex_4f.hex_4b.Thm_Auto_aux_C_faaDiBruno_zero_le
public import Theorems.hex_10.hex_91.Thm_Auto_constantFaaDiBruno
public import Theorems.hex_04.hex_6b.Thm_Auto_aux_C_secondGaussianEstimate_zero_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    C_secondGaussianEstimate N ≤ (2 : ℝ) ^ (20 * (N + 1) ^ 3) := by
  by_cases hN : N = 0
  · subst N
    rw [aux_C_secondGaussianEstimate_zero_eq]
    have hG0 : C_gaussianBumpEstimate 0 ≤ 81 :=
      (constantGaussianBumpEstimate 0).2.1.le
    have hF0 : C_faaDiBruno 0 ≤ 72 := aux_C_faaDiBruno_zero_le
    calc
      8 * C_gaussianBumpEstimate 0 * C_faaDiBruno 0 =
          8 * (C_gaussianBumpEstimate 0 * C_faaDiBruno 0) := by ring
      _ ≤ 8 * (81 * 72) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hG0 hF0 (aux_C_faaDiBruno_nonneg 0)
            (by norm_num : (0 : ℝ) ≤ 81)) (by norm_num)
      _ ≤ (1048576 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ (20 * (0 + 1) ^ 3) := by norm_num
  · let G : ℝ := (2 : ℝ) ^ (8 * (N + 1) ^ 2)
    let F : ℝ := (2 : ℝ) ^ (10 * (N + 1) ^ 3)
    have hGnonneg : 0 ≤ G := by dsimp [G]; positivity
    have hFnonneg : 0 ≤ F := by dsimp [F]; positivity
    have hG (l : ℕ) (hl : l ≤ N) : C_gaussianBumpEstimate l ≤ G := by
      calc
        C_gaussianBumpEstimate l ≤ (2 : ℝ) ^ (8 * (l + 1) ^ 2) :=
          (constantGaussianBumpEstimate l).1
        _ ≤ (2 : ℝ) ^ (8 * (N + 1) ^ 2) := by
          apply pow_le_pow_right₀ (by norm_num)
          exact Nat.mul_le_mul_left 8
            (Nat.pow_le_pow_left (Nat.succ_le_succ hl) 2)
        _ = G := by rfl
    have hF (l : ℕ) (hl : l ≤ N) : C_faaDiBruno (N - l) ≤ F := by
      calc
        C_faaDiBruno (N - l) ≤ (2 : ℝ) ^ (10 * (N - l + 1) ^ 3) :=
          (constantFaaDiBruno (N - l)).1
        _ ≤ (2 : ℝ) ^ (10 * (N + 1) ^ 3) := by
          apply pow_le_pow_right₀ (by norm_num)
          exact Nat.mul_le_mul_left 10
            (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sub_le _ _)) 3)
        _ = F := by rfl
    have hterm (l : ℕ) (hl : l ∈ Finset.range (N + 1)) :
        (N.choose l : ℝ) * Real.rpow (2 * Real.pi) ((l : ℝ) - N) *
          C_gaussianBumpEstimate l * C_faaDiBruno (N - l) ≤
          (2 : ℝ) ^ N * G * F := by
      have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hchoose : (N.choose l : ℝ) ≤ (2 : ℝ) ^ N := by
        exact_mod_cast Nat.choose_le_two_pow N l
      have hrpow : Real.rpow (2 * Real.pi) ((l : ℝ) - N) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos
        · nlinarith [Real.pi_gt_three]
        · have hcast : (l : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlN
          linarith
      have hcoeff : (N.choose l : ℝ) * Real.rpow (2 * Real.pi) ((l : ℝ) - N) ≤
          (2 : ℝ) ^ N := by
        calc
          (N.choose l : ℝ) * Real.rpow (2 * Real.pi) ((l : ℝ) - N) ≤
              (N.choose l : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hrpow (by positivity)
          _ = (N.choose l : ℝ) := by ring
          _ ≤ (2 : ℝ) ^ N := hchoose
      have hGF : C_gaussianBumpEstimate l * C_faaDiBruno (N - l) ≤ G * F :=
        mul_le_mul (hG l hlN) (hF l hlN) (aux_C_faaDiBruno_nonneg (N - l)) hGnonneg
      have hCGCF : 0 ≤ C_gaussianBumpEstimate l * C_faaDiBruno (N - l) :=
        mul_nonneg (aux_C_gaussianBumpEstimate_nonneg l) (aux_C_faaDiBruno_nonneg (N - l))
      calc
        (N.choose l : ℝ) * Real.rpow (2 * Real.pi) ((l : ℝ) - N) *
            C_gaussianBumpEstimate l * C_faaDiBruno (N - l) =
            ((N.choose l : ℝ) * Real.rpow (2 * Real.pi) ((l : ℝ) - N)) *
              (C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) := by ring
        _ ≤ (2 : ℝ) ^ N * (G * F) :=
          mul_le_mul hcoeff hGF hCGCF (by positivity)
        _ = (2 : ℝ) ^ N * G * F := by ring
    have hsum : ∑ l ∈ Finset.range (N + 1),
        (N.choose l : ℝ) * Real.rpow (2 * Real.pi) ((l : ℝ) - N) *
          C_gaussianBumpEstimate l * C_faaDiBruno (N - l) ≤
        ((N + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ N * G * F) := by
      simpa [Finset.card_range, nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul (Finset.range (N + 1))
          (fun l => (N.choose l : ℝ) * Real.rpow (2 * Real.pi) ((l : ℝ) - N) *
            C_gaussianBumpEstimate l * C_faaDiBruno (N - l))
          ((2 : ℝ) ^ N * G * F) (by
            intro l hl
            exact hterm l hl))
    have hcard : ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
      norm_cast
      exact aux_nat_le_two_pow (N + 1)
    have hExponent : 4 + 2 * N + 8 * (N + 1) ^ 2 + 10 * (N + 1) ^ 3 ≤
        20 * (N + 1) ^ 3 := by
      have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      nlinarith
    rw [C_secondGaussianEstimate]
    calc
      8 * ∑ l ∈ Finset.range (N + 1),
          (N.choose l : ℝ) * Real.rpow (2 * Real.pi) ((l : ℝ) - N) *
            C_gaussianBumpEstimate l * C_faaDiBruno (N - l) ≤
          8 * (((N + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ N * G * F)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 8 * ((2 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ N * G * F)) := by
        gcongr
      _ = (2 : ℝ) ^ (4 + 2 * N + 8 * (N + 1) ^ 2 + 10 * (N + 1) ^ 3) := by
        dsimp [G, F]
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add, ← pow_add, ← pow_add,
          ← pow_add]
        congr 1
        omega
      _ ≤ (2 : ℝ) ^ (20 * (N + 1) ^ 3) := by
        exact pow_le_pow_right₀ (by norm_num) hExponent
end Auto
