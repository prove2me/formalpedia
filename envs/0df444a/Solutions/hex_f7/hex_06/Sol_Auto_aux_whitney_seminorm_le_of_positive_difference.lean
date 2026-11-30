-- Prove2me | solution 1 for Auto.aux_whitney_seminorm_le_of_positive_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:17:57.556174+00:00
-- url     : https://prove2.me/submissions/b11afb36-7190-4c6a-94d4-4217fc06523b

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_4c.hex_09.Thm_Auto_aux_prismForm_finset_sum
public import Theorems.hex_51.hex_2e.Thm_Auto_aux_prismForm_sub


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (M0 M1 : KernelSequence 1)
    (hM0 : ∀ j : ℤ, MemW0 (M0 j))
    (hM1 : ∀ j : ℤ, MemW0 (M1 j))
    (hpos : ∀ (j : ℤ) (F : Fin n → SchwartzMap (RealVector n) ℝ),
      0 ≤ prismForm n 1 (by omega) (by omega)
        (fun y => M0 j y - M1 j y) (fun i => F i))
    (hpos1 : ∀ (j : ℤ) (F : Fin n → SchwartzMap (RealVector n) ℝ),
      0 ≤ prismForm n 1 (by omega) (by omega) (M1 j) (fun i => F i)) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j y => M0 j y - M1 j y) ≤
        kernelSequenceSeminorm n 1 (by omega) (by omega) M0 := by
  classical
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  let w : ℝ := min 1
    (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1)))
  have hw : 0 ≤ w := by
    dsimp [w]
    exact le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let K0 : MKernel 1 := fun y => ∑ j ∈ Finset.range J.1, M0 (j : ℤ) y
  let K1 : MKernel 1 := fun y => ∑ j ∈ Finset.range J.1, M1 (j : ℤ) y
  let K : MKernel 1 := fun y => ∑ j ∈ Finset.range J.1,
    (M0 (j : ℤ) y - M1 (j : ℤ) y)
  have hK0 : MemW0 K0 := by
    dsimp [K0]
    apply aux_memW0_finset_sum
    intro j hj
    exact hM0 j
  have hK1 : MemW0 K1 := by
    dsimp [K1]
    apply aux_memW0_finset_sum
    intro j hj
    exact hM1 j
  have hK : MemW0 K := by
    dsimp [K]
    apply aux_memW0_finset_sum
    intro j hj
    exact aux_memW0_sub (hM0 j) (hM1 j)
  have hlin : prismForm n 1 (by omega) (by omega) K (fun i => F.1 i) =
      ∑ j ∈ Finset.range J.1,
        prismForm n 1 (by omega) (by omega)
          (fun y => M0 (j : ℤ) y - M1 (j : ℤ) y) (fun i => F.1 i) := by
    dsimp [K]
    simpa using
      (aux_prismForm_finset_sum (n := n) (k := 1) (by omega) (by omega)
        (Finset.range J.1) (fun j : ℕ => fun y => M0 (j : ℤ) y - M1 (j : ℤ) y)
        (by
          intro j hj
          exact aux_memW0_sub (hM0 j) (hM1 j)) F.1)
  have hlin1 : prismForm n 1 (by omega) (by omega) K1 (fun i => F.1 i) =
      ∑ j ∈ Finset.range J.1,
        prismForm n 1 (by omega) (by omega) (M1 (j : ℤ)) (fun i => F.1 i) := by
    dsimp [K1]
    simpa using
      (aux_prismForm_finset_sum (n := n) (k := 1) (by omega) (by omega)
        (Finset.range J.1) (fun j : ℕ => M1 (j : ℤ))
        (by
          intro j hj
          exact hM1 j) F.1)
  have hposK : 0 ≤ prismForm n 1 (by omega) (by omega) K (fun i => F.1 i) := by
    rw [hlin]
    apply Finset.sum_nonneg
    intro j hj
    exact hpos j F.1
  have hposK1 : 0 ≤ prismForm n 1 (by omega) (by omega) K1 (fun i => F.1 i) := by
    rw [hlin1]
    apply Finset.sum_nonneg
    intro j hj
    exact hpos1 j F.1
  have hKsub : K = fun y => K0 y - K1 y := by
    funext y
    dsimp [K, K0, K1]
    rw [Finset.sum_sub_distrib]
  have hform : prismForm n 1 (by omega) (by omega) K0 (fun i => F.1 i) -
      prismForm n 1 (by omega) (by omega) K1 (fun i => F.1 i) =
        prismForm n 1 (by omega) (by omega) K (fun i => F.1 i) := by
    rw [hKsub]
    exact aux_prismForm_sub (n := n) (k := 1) (by omega) (by omega)
      K0 K1 hK0 hK1 F.1
  have hle : prismForm n 1 (by omega) (by omega) K (fun i => F.1 i) ≤
      prismForm n 1 (by omega) (by omega) K0 (fun i => F.1 i) := by
    rw [← hform]
    exact sub_le_self _ hposK1
  have htarget : ENNReal.ofReal (w *
      |prismForm n 1 (by omega) (by omega) K (fun i => F.1 i)|) ≤
      ENNReal.ofReal (w *
        |prismForm n 1 (by omega) (by omega) K0 (fun i => F.1 i)|) := by
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg hposK, abs_of_nonneg]
    · exact mul_le_mul_of_nonneg_left hle hw
    · exact le_trans hposK hle
  change ENNReal.ofReal (w *
      |prismForm n 1 (by omega) (by omega) K (fun i => F.1 i)|) ≤ _
  calc
    _ ≤ ENNReal.ofReal (w *
        |prismForm n 1 (by omega) (by omega) K0 (fun i => F.1 i)|) := htarget
    _ ≤ ⨆ F : NormalizedFunctionTuple n,
      ENNReal.ofReal (min 1
        (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
          |prismForm n 1 (by omega) (by omega)
            (fun y => ∑ j ∈ Finset.range J.1, M0 (j : ℤ) y)
            (fun i => F.1 i)|) := by
        dsimp [w, K0]
        exact le_iSup (fun F : NormalizedFunctionTuple n =>
          ENNReal.ofReal (min 1
            (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
              |prismForm n 1 (by omega) (by omega)
                (fun y => ∑ j ∈ Finset.range J.1, M0 (j : ℤ) y)
                (fun i => F.1 i)|)) F
    _ ≤ ⨆ J : {J : ℕ // 0 < J}, ⨆ F : NormalizedFunctionTuple n,
      ENNReal.ofReal (min 1
        (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
          |prismForm n 1 (by omega) (by omega)
            (fun y => ∑ j ∈ Finset.range J.1, M0 (j : ℤ) y)
            (fun i => F.1 i)|) := by
      exact le_iSup (fun J : {J : ℕ // 0 < J} => ⨆ F : NormalizedFunctionTuple n,
        ENNReal.ofReal (min 1
          (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) *
            |prismForm n 1 (by omega) (by omega)
              (fun y => ∑ j ∈ Finset.range J.1, M0 (j : ℤ) y)
              (fun i => F.1 i)|)) J
end Auto
