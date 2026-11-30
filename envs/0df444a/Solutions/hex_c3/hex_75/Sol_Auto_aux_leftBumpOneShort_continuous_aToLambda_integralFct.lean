-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_continuous_aToLambda_integralFct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:41:07.684694+00:00
-- url     : https://prove2.me/submissions/7ca1f4df-928c-4ad6-bf00-dbc3cadb7bf9

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_ec.hex_81.Thm_Auto_aux_leftBumpOneShort_lintegral_energy_eq_prism_of_setIntegral
public import Theorems.hex_07.hex_0f.Thm_Auto_aux_leftBumpOneShort_mToK_integralM_eq_setIntegral
public import Theorems.hex_bc.hex_c3.Thm_Auto_aux_leftBumpOneShort_energy_eq_scaleK_prism
public import Theorems.hex_aa.hex_53.Thm_Auto_aux_leftBumpOneShort_prism_parameter_integrable
public import Theorems.hex_c8.hex_fd.Thm_Auto_aux_leftBumpOneShort_prism_scaleK_nonnegative
public import Theorems.hex_29.hex_a7.Thm_Auto_aux_leftBumpOneShort_scaleK_prism_joint_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (d : ℕ) (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    ∫⁻ t in Set.Icc (1 : ℝ) 2,
      ENNReal.ofReal t⁻¹ *
        eLpNorm (twistedAverageAtScale (s * t) (fun x => psi x)
          (fun i x => f i x)) 2 volume ^ 2 =
      ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (aux_leftBumpOneShort_integralM s psi)
          (fun i x => Auto.aux_aToLambda.transformedFunctions f i x)) := by
  let F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ :=
    Auto.aux_aToLambda.transformedFunctions f
  have hInt := aux_leftBumpOneShort_scaleK_prism_joint_integrable d s hs psi F
  have hPint := aux_leftBumpOneShort_prism_parameter_integrable
    (aux_leftBumpOneShort_scaleK s psi) F hInt
  have hPnonneg : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
      0 ≤ prismBrascampLiebForm (d + 1) 1 (by omega) (by omega)
        (aux_leftBumpOneShort_scaleK s psi t) (fun i x => F i x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact aux_leftBumpOneShort_prism_scaleK_nonnegative d s hs psi t
      (lt_of_lt_of_le zero_lt_one ht.1) F
  have hE : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
      ENNReal.ofReal t⁻¹ *
        eLpNorm (twistedAverageAtScale (s * t) (fun x => psi x)
          (fun i x => f i x)) 2 volume ^ 2 =
        ENNReal.ofReal
          (prismBrascampLiebForm (d + 1) 1 (by omega) (by omega)
            (aux_leftBumpOneShort_scaleK s psi t) (fun i x => F i x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [F] using aux_leftBumpOneShort_energy_eq_scaleK_prism d s hs psi t
      (lt_of_lt_of_le zero_lt_one ht.1) f
  have hmain := aux_leftBumpOneShort_lintegral_energy_eq_prism_of_setIntegral
    (K := aux_leftBumpOneShort_scaleK s psi)
    (Kint := mToK 1 (by omega) (aux_leftBumpOneShort_integralM s psi)) F
    (fun t => ENNReal.ofReal t⁻¹ *
      eLpNorm (twistedAverageAtScale (s * t) (fun x => psi x)
        (fun i x => f i x)) 2 volume ^ 2)
    (aux_leftBumpOneShort_mToK_integralM_eq_setIntegral s hs psi)
    hInt hPint hPnonneg hE
  simpa [prismForm, F] using hmain
end Auto
