-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_le_of_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:07:57.866926+00:00
-- url     : https://prove2.me/submissions/9cdbd6e6-7944-43b9-b07f-26f16748eef8

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_28.hex_18.Thm_Auto_mToK_eLpNorm_one_le
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0
public import Theorems.hex_bb.hex_fa.Thm_Auto_prismBLInequality


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (B : ℤ → MKernel k) (M : KernelSequence k)
    (hB : ∀ j, MemW0 (B j))
    (hBnorm : ∀ j, eLpNorm (B j) 1 volume ≤ ENNReal.ofReal C)
    (htel : ∀ J y, (∑ j ∈ Finset.range J, M (j : ℤ) y) =
      B (-1) y - B ((J : ℤ) - 1) y) :
    kernelSequenceSeminorm n k hk hkn M ≤ ENNReal.ofReal (2 * C) := by
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  let D : MKernel k := fun y => B (-1) y - B ((J.1 : ℤ) - 1) y
  have hD : MemW0 D := by
    exact aux_memW0_sub (hB (-1)) (hB ((J.1 : ℤ) - 1))
  have hK : MemW0 (mToK k hk D) :=
    mToK_memW0 n k hk hkn D hD
  have hDnorm : eLpNorm D 1 volume ≤ ENNReal.ofReal (2 * C) := by
    calc
      eLpNorm D 1 volume ≤ eLpNorm (B (-1)) 1 volume +
          eLpNorm (B ((J.1 : ℤ) - 1)) 1 volume := by
        exact eLpNorm_sub_le (hB (-1)).1.aestronglyMeasurable
          (hB ((J.1 : ℤ) - 1)).1.aestronglyMeasurable le_rfl
      _ ≤ ENNReal.ofReal C + ENNReal.ofReal C := by
        gcongr
        · exact hBnorm (-1)
        · exact hBnorm ((J.1 : ℤ) - 1)
      _ = ENNReal.ofReal (2 * C) := by
        rw [← ENNReal.ofReal_add hC hC]
        congr 1
        ring
  have hKnorm : eLpNorm (mToK k hk D) 1 volume ≤ ENNReal.ofReal (2 * C) :=
    (mToK_eLpNorm_one_le n k hk hkn D hD).trans hDnorm
  have hprism : ‖prismForm n k hk hkn D (fun i => F.1 i)‖ₑ ≤
      ENNReal.ofReal (2 * C) := by
    change ‖prismBrascampLiebForm n k hk hkn (mToK k hk D)
      (fun i x => F.1 i x)‖ₑ ≤ _
    exact (prismBLInequality n k hk hkn (mToK k hk D) hK F.1 F.2).trans hKnorm
  have hform :
      prismForm n k hk hkn (fun y => ∑ j ∈ Finset.range J.1, M (j : ℤ) y)
        (fun i => F.1 i) = prismForm n k hk hkn D (fun i => F.1 i) := by
    congr 1
    funext y
    exact htel J.1 y
  rw [hform]
  have hmin : 0 ≤ min 1
      (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1))) :=
    le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc
    ENNReal.ofReal
        (min 1 (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1))) *
          |prismForm n k hk hkn D (fun i => F.1 i)|) =
        ENNReal.ofReal (min 1
          (Real.rpow (J.1 : ℝ) (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)))) *
          ‖prismForm n k hk hkn D (fun i => F.1 i)‖ₑ := by
      rw [ENNReal.ofReal_mul hmin, ← Real.enorm_eq_ofReal_abs]
    _ ≤ 1 * ‖prismForm n k hk hkn D (fun i => F.1 i)‖ₑ := by
      gcongr
      exact ENNReal.ofReal_le_one.mpr (min_le_left _ _)
    _ ≤ 1 * ENNReal.ofReal (2 * C) := by gcongr
    _ = ENNReal.ofReal (2 * C) := by simp
end Auto
