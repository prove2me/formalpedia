-- Prove2me | solution 1 for Auto.aux_C_meanFourScaleGaussianKernel_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:50:30.009684+00:00
-- url     : https://prove2.me/submissions/050835dc-867f-418d-87dd-ae3ccc20f8de

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_e7.hex_89.Thm_Auto_aux_C_meanValueBumpEstimate_le
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_16.hex_65.Thm_Auto_constantGaussianBumpEstimate
public import Theorems.hex_6f.hex_08.Thm_Auto_constantSecondGaussianEstimate
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_2a.hex_f7.Thm_Auto_aux_mean_maxUpTo_le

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
    C_meanFourScaleGaussianKernel N ≤ (2 : ℝ) ^ (30 * (N + 1) ^ 3) := by
  let K : ℝ := (2 : ℝ) ^ (2 * N + 1)
  let G : ℝ := (2 : ℝ) ^ (8 * (N + 1) ^ 2)
  let S : ℝ := (2 : ℝ) ^ (N + 20 * (N + 1) ^ 3)
  let M : ℝ := aux_maxUpTo C_gaussianBumpEstimate N
  let T : ℝ := aux_maxUpTo (fun n => (2 : ℝ) ^ n * C_secondGaussianEstimate n) N
  have hK : C_meanValueBumpEstimate N ≤ K := by
    simpa only [K] using aux_C_meanValueBumpEstimate_le N
  have hM : M ≤ G := by
    dsimp [M, G]
    apply aux_mean_maxUpTo_le
    intro n hn
    calc
      C_gaussianBumpEstimate n ≤ (2 : ℝ) ^ (8 * (n + 1) ^ 2) :=
        (constantGaussianBumpEstimate n).1
      _ ≤ (2 : ℝ) ^ (8 * (N + 1) ^ 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        exact Nat.mul_le_mul_left 8
          (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 2)
  have hT : T ≤ S := by
    dsimp [T, S]
    apply aux_mean_maxUpTo_le
    intro n hn
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hn
    have hsecond : C_secondGaussianEstimate n ≤ (2 : ℝ) ^ (20 * (N + 1) ^ 3) := by
      calc
        C_secondGaussianEstimate n ≤ (2 : ℝ) ^ (20 * (n + 1) ^ 3) :=
          (constantSecondGaussianEstimate n).1
        _ ≤ (2 : ℝ) ^ (20 * (N + 1) ^ 3) := by
          apply pow_le_pow_right₀ (by norm_num)
          exact Nat.mul_le_mul_left 20
            (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 3)
    calc
      (2 : ℝ) ^ n * C_secondGaussianEstimate n ≤
          (2 : ℝ) ^ N * (2 : ℝ) ^ (20 * (N + 1) ^ 3) :=
        mul_le_mul hpow hsecond (aux_C_secondGaussianEstimate_nonneg n) (by positivity)
      _ = (2 : ℝ) ^ (N + 20 * (N + 1) ^ 3) := by rw [← pow_add]
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    exact (aux_C_gaussianBumpEstimate_nonneg 0).trans
      (aux_le_maxUpTo C_gaussianBumpEstimate (Nat.zero_le _))
  have hTnonneg : 0 ≤ T := by
    dsimp [T]
    have hzero : 0 ≤ (2 : ℝ) ^ 0 * C_secondGaussianEstimate 0 := by
      simpa using aux_C_secondGaussianEstimate_nonneg 0
    exact hzero.trans
      (aux_le_maxUpTo (fun n => (2 : ℝ) ^ n * C_secondGaussianEstimate n) (Nat.zero_le _))
  have hfirst : 5 * C_meanValueBumpEstimate N * M ≤ 5 * K * G := by
    have hKG : C_meanValueBumpEstimate N * M ≤ K * G :=
      mul_le_mul hK hM hMnonneg (by positivity)
    nlinarith [hKG]
  have hsecond : 4 * C_meanValueBumpEstimate N * T ≤ 4 * K * S := by
    have hKT : C_meanValueBumpEstimate N * T ≤ K * S :=
      mul_le_mul hK hT hTnonneg (by positivity)
    nlinarith [hKT]
  have hcubeOne : 1 ≤ (N + 1) ^ 3 := by
    calc
      1 = 1 ^ 3 := by norm_num
      _ ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.zero_le _)) 3
  have hNcube : N ≤ (N + 1) ^ 3 := by
    calc
      N ≤ N + 1 := Nat.le_succ _
      _ = (N + 1) ^ 1 := by simp
      _ ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hsqCube : (N + 1) ^ 2 ≤ (N + 1) ^ 3 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hExpFirst : 4 + 2 * N + 8 * (N + 1) ^ 2 ≤ 30 * (N + 1) ^ 3 - 1 := by
    omega
  have hExpSecond : 3 * N + 3 + 20 * (N + 1) ^ 3 ≤ 30 * (N + 1) ^ 3 - 1 := by
    omega
  have hfirstPow : 5 * K * G ≤ (2 : ℝ) ^ (30 * (N + 1) ^ 3 - 1) := by
    calc
      5 * K * G ≤ 8 * K * G := by
        have hKGnonneg : 0 ≤ K * G := mul_nonneg (by dsimp [K]; positivity)
          (by dsimp [G]; positivity)
        nlinarith
      _ = (2 : ℝ) ^ (4 + 2 * N + 8 * (N + 1) ^ 2) := by
        dsimp [K, G]
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ (2 : ℝ) ^ (30 * (N + 1) ^ 3 - 1) :=
        pow_le_pow_right₀ (by norm_num) hExpFirst
  have hsecondPow : 4 * K * S ≤ (2 : ℝ) ^ (30 * (N + 1) ^ 3 - 1) := by
    calc
      4 * K * S = (2 : ℝ) ^ (3 * N + 3 + 20 * (N + 1) ^ 3) := by
        dsimp [K, S]
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ (2 : ℝ) ^ (30 * (N + 1) ^ 3 - 1) :=
        pow_le_pow_right₀ (by norm_num) hExpSecond
  have htargetPos : 0 < 30 * (N + 1) ^ 3 := by positivity
  rw [C_meanFourScaleGaussianKernel]
  change 5 * C_meanValueBumpEstimate N * M + 4 * C_meanValueBumpEstimate N * T ≤ _
  calc
    5 * C_meanValueBumpEstimate N * M + 4 * C_meanValueBumpEstimate N * T ≤
        5 * K * G + 4 * K * S := add_le_add hfirst hsecond
    _ ≤ (2 : ℝ) ^ (30 * (N + 1) ^ 3 - 1) +
        (2 : ℝ) ^ (30 * (N + 1) ^ 3 - 1) := add_le_add hfirstPow hsecondPow
    _ = (2 : ℝ) ^ (30 * (N + 1) ^ 3) := by
      calc
        (2 : ℝ) ^ (30 * (N + 1) ^ 3 - 1) +
            (2 : ℝ) ^ (30 * (N + 1) ^ 3 - 1) =
            (2 : ℝ) ^ (30 * (N + 1) ^ 3 - 1) * 2 := by ring
        _ = (2 : ℝ) ^ ((30 * (N + 1) ^ 3 - 1) + 1) := (pow_succ _ _).symm
        _ = (2 : ℝ) ^ (30 * (N + 1) ^ 3) := by
          congr 1
end Auto
