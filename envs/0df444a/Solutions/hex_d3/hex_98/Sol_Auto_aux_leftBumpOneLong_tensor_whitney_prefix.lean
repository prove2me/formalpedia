-- Prove2me | solution 1 for Auto.aux_leftBumpOneLong_tensor_whitney_prefix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:06:04.831675+00:00
-- url     : https://prove2.me/submissions/c70ec190-560b-42e1-8e70-81c5e44e7854

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_56.hex_7e.Thm_Auto_aux_mainAuxOne_prefix_from_seminorm
public import Theorems.hex_40.hex_a1.Thm_Auto_aux_leftBumpOneLong_tensor_sequence_eq
public import Theorems.hex_23.hex_26.Thm_Auto_aToLambda_fin_sum
public import Theorems.hex_e3.hex_e2.Thm_Auto_aux_kernelSequenceSeminorm_const_mul
public import Theorems.hex_ea.hex_c9.Thm_Auto_existsUniversalPair
public import Theorems.hex_f4.hex_a9.Thm_Auto_inductPositiveTermsReductionWhitney


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a) (psi : SchwartzMap ℝ ℝ)
    (c : ℝ) (hc : 0 < c) (Psi : WhitneyKernelData)
    (hkernel : Psi.kernel = fun v => c * tensorSquare psi v)
    (f : ReductionNormalizedTuple n) (J : ℕ) (hJ : 0 < J) :
    ∑ j : Fin J,
      eLpNorm (twistedAverageAtScale (a (j : ℤ)) (fun x => psi x)
        (fun i x => f.1 i x)) 2 volume ^ 2 ≤
      ENNReal.ofReal (c⁻¹ * C_inductPositiveTermsReductionWhitney n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  classical
  let phi : Fin J → SchwartzMap ℝ ℝ := fun j =>
    aux_mainAuxOne_windowSchwartz psi (a (j : ℤ)) (ha (j : ℤ)).1
  obtain ⟨F, hFnorm, hsum⟩ := aToLambda_fin_sum (n := n) (J := J) (by omega) phi f.1
  let Fnorm : NormalizedFunctionTuple n := ⟨F, by
    intro i
    convert (hFnorm i ((2 : ℝ≥0∞) ^ (i.val + min (n - i.val) 2))).trans
      (f.2 i) using 1; norm_num⟩
  let M : KernelSequence 1 := fun j y => aux_liftPlaneKernel
    (tensorSquare (aux_mainAuxOne_windowSchwartz psi (a j) (ha j).1)) y
  let N : KernelSequence 1 := aux_whitneySequence Psi.kernel a
  obtain ⟨phi0, phi1, hpair⟩ := existsUniversalPair
  have hNbound : kernelSequenceSeminorm n 1 (by omega) (by omega) N ≤
      ENNReal.ofReal (C_inductPositiveTermsReductionWhitney n) := by
    dsimp [N]
    exact inductPositiveTermsReductionWhitney hn a ha phi0 phi1 hpair Psi
  have hseq : M = fun j y => c⁻¹ * N j y := by
    funext j y
    dsimp [M, N]
    rw [hkernel]
    exact aux_leftBumpOneLong_tensor_sequence_eq psi c hc.ne' a ha j y
  have hMbound : kernelSequenceSeminorm n 1 (by omega) (by omega) M ≤
      ENNReal.ofReal (c⁻¹ * C_inductPositiveTermsReductionWhitney n) := by
    rw [hseq, aux_kernelSequenceSeminorm_const_mul (by omega) (by omega) c⁻¹
      (inv_nonneg.mpr hc.le)]
    calc
      ENNReal.ofReal c⁻¹ * kernelSequenceSeminorm n 1 (by omega) (by omega) N ≤
          ENNReal.ofReal c⁻¹ * ENNReal.ofReal (C_inductPositiveTermsReductionWhitney n) :=
        mul_le_mul_of_nonneg_left hNbound bot_le
      _ = ENNReal.ofReal (c⁻¹ * C_inductPositiveTermsReductionWhitney n) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  have hprefix := aux_mainAuxOne_prefix_from_seminorm hn M
    (c⁻¹ * C_inductPositiveTermsReductionWhitney n) hMbound J hJ Fnorm
  have hleft :
      (∑ j : Fin J,
        eLpNorm (twistedAverageAtScale (a (j : ℤ)) (fun x => psi x)
          (fun i x => f.1 i x)) 2 volume ^ 2) =
      ∑ j : Fin J,
        eLpNorm (twistedAverage (phi j) (fun i x => f.1 i x)) 2 volume ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [phi]
    unfold twistedAverage twistedAverageAtScale
    congr 1
  have hkernel' :
      (fun y : RealVector 1 × RealVector 1 =>
        ∑ j : Fin J, phi j (y.1 0) * phi j (y.2 0)) =
      fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y := by
    funext y
    let g : ℕ → ℝ := fun r => if hr : r < J then M (r : ℤ) y else 0
    calc
      (∑ j : Fin J, phi j (y.1 0) * phi j (y.2 0)) =
          ∑ r ∈ Finset.range J, g r := by
            rw [← Fin.sum_univ_eq_sum_range g J]
            apply Finset.sum_congr rfl
            intro j hj
            dsimp [g]
            rw [if_pos j.2]
            simp only [M, phi, aux_liftPlaneKernel, tensorSquare]
      _ = ∑ r ∈ Finset.range J, M (r : ℤ) y := by
            apply Finset.sum_congr rfl
            intro r hr
            dsimp [g]
            rw [if_pos (Finset.mem_range.mp hr)]
  have hsum' :
      (∑ j : Fin J,
        eLpNorm (twistedAverage (phi j) (fun i x => f.1 i x)) 2 volume ^ 2) =
      ENNReal.ofReal
        (prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
          (fun i x => F i x)) := by
    rw [hsum, hkernel']
  calc
    ∑ j : Fin J,
        eLpNorm (twistedAverageAtScale (a (j : ℤ)) (fun x => psi x)
          (fun i x => f.1 i x)) 2 volume ^ 2 =
        ENNReal.ofReal
          (prismForm n 1 (by omega) (by omega)
            (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
            (fun i x ↦ F i x)) := hleft.trans hsum'
    _ ≤ ENNReal.ofReal
        |prismForm n 1 (by omega) (by omega)
          (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y)
          (fun i x => F i x)| :=
      ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ENNReal.ofReal (c⁻¹ * C_inductPositiveTermsReductionWhitney n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
      simpa [Fnorm] using hprefix
end Auto
