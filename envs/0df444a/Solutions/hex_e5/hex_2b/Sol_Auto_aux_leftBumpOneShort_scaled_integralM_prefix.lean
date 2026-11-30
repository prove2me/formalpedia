-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_scaled_integralM_prefix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:06:02.839513+00:00
-- url     : https://prove2.me/submissions/17aa6707-6126-4325-ad4b-0f8721eef187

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
public import Theorems.hex_34.hex_c1.Thm_Auto_aux_leftBumpOneShort_whitneySequence_integralM_eq
public import Theorems.hex_9f.hex_3f.Thm_Auto_aux_leftBumpOneShort_prismForm_const_mul
public import Theorems.hex_54.hex_0e.Thm_Auto_aux_leftBumpOneShort_whitneySequence_memW0
public import Theorems.hex_bf.hex_a4.Thm_Auto_aux_leftBumpOneShort_whitneySequence_form_nonneg
public import Theorems.hex_e2.hex_02.Thm_Auto_aux_leftBumpOneShort_prismForm_finset_sum
public import Theorems.hex_de.hex_72.Thm_Auto_aux_aToLambda_transformedFunctions_eLpNorm
public import Theorems.hex_f4.hex_a9.Thm_Auto_inductPositiveTermsReductionWhitney


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {d J : ℕ} (hd : 1 ≤ d)
    (D P c : ℝ) (hD : 0 < D) (hc : 0 < c) (hPc : D * c = P)
    (psi : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) (ha : SpacedSequence a)
    (f : ReductionNormalizedTuple (d + 1)) (hJ : 0 < J)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData)
    (hPsi : Psi.kernel = fun v : RealPlane => c *
      integralFctKernel (fun x => psi x) (WithLp.toLp 2 ![v.1, v.2]))
    (E : Fin J → ℝ≥0∞)
    (henergy : ∀ j : Fin J,
      E j = ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (aux_leftBumpOneShort_integralM (a (j : ℤ)) psi)
          (fun i x =>
            Auto.aux_aToLambda.transformedFunctions f.1 i x))) :
    ∑ j : Fin J, ENNReal.ofReal P * E j ≤
      ENNReal.ofReal (D * C_inductPositiveTermsReductionWhitney (d + 1)) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1)) := by
  classical
  let F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ :=
    Auto.aux_aToLambda.transformedFunctions f.1
  let Fnorm : NormalizedFunctionTuple (d + 1) := ⟨F, by
    intro i
    dsimp [F]
    convert
      (Auto.aux_aToLambda.transformedFunctions_eLpNorm f.1 i
        ((2 : ℝ≥0∞) ^ (i.val + min (d + 1 - i.val) 2))).trans (f.2 i) using 1;
      norm_num⟩
  let M : KernelSequence 1 := aux_whitneySequence Psi.kernel a
  have hMbound : kernelSequenceSeminorm (d + 1) 1 (by omega) (by omega) M ≤
      ENNReal.ofReal (C_inductPositiveTermsReductionWhitney (d + 1)) := by
    dsimp [M]
    exact inductPositiveTermsReductionWhitney (by omega) a ha phi0 phi1 hpair Psi
  have hseq : M = fun j y => c * aux_leftBumpOneShort_integralM (a j) psi y := by
    dsimp [M]
    rw [hPsi]
    exact aux_leftBumpOneShort_whitneySequence_integralM_eq c psi a
  have henergyF (j : Fin J) : E j = ENNReal.ofReal
      (prismForm (d + 1) 1 (by omega) (by omega)
        (aux_leftBumpOneShort_integralM (a (j : ℤ)) psi) (fun i x => F i x)) := by
    simpa [F] using henergy j
  have hMmem (j : Fin J) : MemW0 (M (j : ℤ)) := by
    dsimp [M]
    exact aux_leftBumpOneShort_whitneySequence_memW0 Psi a ha (j : ℤ)
  have hMform (j : Fin J) : 0 ≤
      prismForm (d + 1) 1 (by omega) (by omega) (M (j : ℤ))
        (fun i x => F i x) := by
    dsimp [M]
    exact aux_leftBumpOneShort_whitneySequence_form_nonneg (by omega)
      Psi a ha (j : ℤ) F
  have hMscale (j : Fin J) :
      prismForm (d + 1) 1 (by omega) (by omega) (M (j : ℤ))
          (fun i x => F i x) =
        c * prismForm (d + 1) 1 (by omega) (by omega)
          (aux_leftBumpOneShort_integralM (a (j : ℤ)) psi) (fun i x => F i x) := by
    rw [hseq]
    exact aux_leftBumpOneShort_prismForm_const_mul (n := d + 1) (by omega) c
      (aux_leftBumpOneShort_integralM (a (j : ℤ)) psi) (fun i x => F i x)
  have hformsum :
      prismForm (d + 1) 1 (by omega) (by omega)
        (fun y => ∑ j : Fin J, M (j : ℤ) y) (fun i x => F i x) =
      ∑ j : Fin J, prismForm (d + 1) 1 (by omega) (by omega)
        (M (j : ℤ)) (fun i x => F i x) := by
    exact aux_leftBumpOneShort_prismForm_finset_sum (by omega)
      (fun j => M (j : ℤ)) hMmem F
  have hsumNonneg : 0 ≤ prismForm (d + 1) 1 (by omega) (by omega)
      (fun y => ∑ j : Fin J, M (j : ℤ) y) (fun i x => F i x) := by
    rw [hformsum]
    exact Finset.sum_nonneg fun j _ => hMform j
  have hsumKernel :
      (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y) =
        fun y => ∑ j : Fin J, M (j : ℤ) y := by
    funext y
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => M (j : ℤ) y) J]
  have hprefix := aux_mainAuxOne_prefix_from_seminorm (by omega) M
    (C_inductPositiveTermsReductionWhitney (d + 1)) hMbound J hJ Fnorm
  have hprefix' : ENNReal.ofReal
      |prismForm (d + 1) 1 (by omega) (by omega)
        (fun y => ∑ j : Fin J, M (j : ℤ) y) (fun i x => F i x)| ≤
      ENNReal.ofReal (C_inductPositiveTermsReductionWhitney (d + 1)) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1)) := by
    rw [← hsumKernel]
    simpa [Fnorm] using hprefix
  have hP : 0 ≤ P := by rw [← hPc]; positivity
  have hleft : ∑ j : Fin J, ENNReal.ofReal P * E j =
      ENNReal.ofReal D * ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (fun y => ∑ j : Fin J, M (j : ℤ) y) (fun i x => F i x)) := by
    calc
      ∑ j : Fin J, ENNReal.ofReal P * E j =
          ∑ j : Fin J, ENNReal.ofReal D * ENNReal.ofReal
            (prismForm (d + 1) 1 (by omega) (by omega)
              (M (j : ℤ)) (fun i x => F i x)) := by
            apply Finset.sum_congr rfl
            intro j _
            calc
              ENNReal.ofReal P * E j = ENNReal.ofReal P * ENNReal.ofReal
                  (prismForm (d + 1) 1 (by omega) (by omega)
                    (aux_leftBumpOneShort_integralM (a (j : ℤ)) psi)
                    (fun i x => F i x)) := by rw [henergyF]
              _ = ENNReal.ofReal (P * prismForm (d + 1) 1 (by omega) (by omega)
                    (aux_leftBumpOneShort_integralM (a (j : ℤ)) psi)
                    (fun i x => F i x)) := (ENNReal.ofReal_mul hP).symm
              _ = ENNReal.ofReal (D * prismForm (d + 1) 1 (by omega) (by omega)
                    (M (j : ℤ)) (fun i x => F i x)) := by
                    congr 1
                    rw [← hPc, hMscale]
                    ring
              _ = ENNReal.ofReal D * ENNReal.ofReal
                  (prismForm (d + 1) 1 (by omega) (by omega)
                    (M (j : ℤ)) (fun i x => F i x)) := ENNReal.ofReal_mul hD.le
      _ = ENNReal.ofReal D * ∑ j : Fin J, ENNReal.ofReal
          (prismForm (d + 1) 1 (by omega) (by omega)
            (M (j : ℤ)) (fun i x => F i x)) := by rw [Finset.mul_sum]
      _ = ENNReal.ofReal D * ENNReal.ofReal
          (∑ j : Fin J, prismForm (d + 1) 1 (by omega) (by omega)
            (M (j : ℤ)) (fun i x => F i x)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            exact hMform j
      _ = ENNReal.ofReal D * ENNReal.ofReal
          (prismForm (d + 1) 1 (by omega) (by omega)
            (fun y => ∑ j : Fin J, M (j : ℤ) y) (fun i x => F i x)) := by
            rw [hformsum]
  calc
    ∑ j : Fin J, ENNReal.ofReal P * E j =
        ENNReal.ofReal D * ENNReal.ofReal
          (prismForm (d + 1) 1 (by omega) (by omega)
            (fun y => ∑ j : Fin J, M (j : ℤ) y) (fun i x => F i x)) := hleft
    _ = ENNReal.ofReal D * ENNReal.ofReal
        |prismForm (d + 1) 1 (by omega) (by omega)
          (fun y => ∑ j : Fin J, M (j : ℤ) y) (fun i x => F i x)| := by
          rw [abs_of_nonneg hsumNonneg]
    _ ≤ ENNReal.ofReal D *
        (ENNReal.ofReal (C_inductPositiveTermsReductionWhitney (d + 1)) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1))) :=
      mul_le_mul_of_nonneg_left hprefix' bot_le
    _ = (ENNReal.ofReal D *
        ENNReal.ofReal (C_inductPositiveTermsReductionWhitney (d + 1))) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1)) := by ac_rfl
    _ = ENNReal.ofReal (D * C_inductPositiveTermsReductionWhitney (d + 1)) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1)) := by
      rw [← ENNReal.ofReal_mul hD.le]
end Auto
