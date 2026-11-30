-- Prove2me | solution 1 for Auto.aux_kernelSequenceSeminorm_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:20:14.593295+00:00
-- url     : https://prove2.me/submissions/d0c5276e-cabe-4a59-adfa-12a4ad60da26

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (c : ℝ) (hc : 0 ≤ c) (M : KernelSequence k) :
    kernelSequenceSeminorm n k hk hkn (fun j y => c * M j y) =
      ENNReal.ofReal c * kernelSequenceSeminorm n k hk hkn M := by
  classical
  have hprism (J : {J : ℕ // 0 < J}) (F : NormalizedFunctionTuple n) :
      prismForm n k hk hkn
          (fun y => ∑ j ∈ Finset.range J.1, c * M (j : ℤ) y)
          (fun a => F.1 a) =
        c * prismForm n k hk hkn
          (fun y => ∑ j ∈ Finset.range J.1, M (j : ℤ) y)
          (fun a => F.1 a) := by
    have hsum :
        (fun y => ∑ j ∈ Finset.range J.1, c * M (j : ℤ) y) =
          fun y => c * ∑ j ∈ Finset.range J.1, M (j : ℤ) y := by
      funext y
      rw [Finset.mul_sum]
    rw [hsum]
    unfold prismForm mToK prismBrascampLiebForm
    have hinter (z : RealVector k × ℝ) :
        (∫ p : RealVector (k - 1),
          (fun y => c * ∑ j ∈ Finset.range J.1, M (j : ℤ) y)
            (mToKPoint k hk z p)) =
          c * ∫ p : RealVector (k - 1),
            (fun y => ∑ j ∈ Finset.range J.1, M (j : ℤ) y)
              (mToKPoint k hk z p) := by
      change (∫ p : RealVector (k - 1), c *
        (fun y => ∑ j ∈ Finset.range J.1, M (j : ℤ) y)
          (mToKPoint k hk z p)) = _
      rw [integral_const_mul]
    simp_rw [hinter]
    simp_rw [mul_assoc]
    simp_rw [integral_const_mul]
  unfold kernelSequenceSeminorm
  simp_rw [hprism]
  simp only [abs_mul, abs_of_nonneg hc]
  simp_rw [← mul_assoc]
  have hscale (w x : ℝ) :
      ENNReal.ofReal ((w * c) * x) =
        ENNReal.ofReal c * ENNReal.ofReal (w * x) := by
    calc
      ENNReal.ofReal ((w * c) * x) = ENNReal.ofReal (c * (w * x)) := by
        congr 1
        ring
      _ = ENNReal.ofReal c * ENNReal.ofReal (w * x) := ENNReal.ofReal_mul hc
  simp_rw [hscale]
  rw [ENNReal.mul_iSup]
  congr 1
  funext J
  rw [ENNReal.mul_iSup]
end Auto
