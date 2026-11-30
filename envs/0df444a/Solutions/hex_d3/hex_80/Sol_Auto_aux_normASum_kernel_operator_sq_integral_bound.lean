-- Prove2me | solution 1 for Auto.aux_normASum_kernel_operator_sq_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:40.991245+00:00
-- url     : https://prove2.me/submissions/7cd66896-c206-4d2d-aeba-3fcff3313d38

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_7a.hex_dd.Thm_Auto_aux_normASum_E1_to_real_measurePreserving
public import Theorems.hex_60.hex_18.Thm_Auto_aux_normASum_E1_integral_eq_real
public import Theorems.hex_e8.hex_75.Thm_Auto_aux_normASum_kernel_operator_memLp
public import Theorems.hex_01.hex_83.Thm_Auto_MemW0_aux_memW0_slice
public import Theorems.hex_e6.hex_ef.Thm_Auto_MemW0_memLp
public import Theorems.hex_e7.hex_14.Thm_Auto_aux_abs_integral_mul_le_holder
public import Theorems.hex_cd.hex_74.Thm_Auto_aux_weightedCauchySchwarz_square_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → ℝ)
    (hK0 : MemW0 K) (hK2 : MemLp K 2 volume)
    (chi : ℝ → ℝ) (hchi : MemLp chi 2 volume) :
    (∫ x : EuclideanSpace ℝ (Fin n),
      (∫ s : EuclideanSpace ℝ (Fin 1), chi (s 0) * K (x, s)) ^ 2) ≤
      (∫ s : ℝ, chi s ^ 2) * (∫ z, K z ^ 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let E1 := EuclideanSpace ℝ (Fin 1)
  let chi1 : E1 → ℝ := fun s => chi (s 0)
  let A : E → ℝ := fun x => ∫ s : E1, chi1 s * K (x, s)
  have hchi1 : MemLp chi1 2 volume := by
    have h := hchi.comp_measurePreserving aux_normASum_E1_to_real_measurePreserving
    simpa [chi1, Function.comp_def] using h
  have hA : MemLp A 2 volume := by
    simpa [A, chi1] using aux_normASum_kernel_operator_memLp K hK0 hK2 chi hchi
  have hKsq : Integrable (fun z : E × E1 => K z ^ 2)
      ((volume : Measure E).prod (volume : Measure E1)) := by
    simpa only [Measure.volume_eq_prod] using hK2.integrable_sq
  have hB : Integrable (fun x : E => ∫ s : E1, K (x, s) ^ 2) volume := by
    exact hKsq.integral_prod_left
  have hCnonneg : 0 ≤ ∫ s : E1, chi1 s ^ 2 := by
    apply integral_nonneg
    intro s
    exact sq_nonneg _
  have hBnonneg (x : E) : 0 ≤ ∫ s : E1, K (x, s) ^ 2 := by
    apply integral_nonneg
    intro s
    exact sq_nonneg _
  have hpoint (x : E) : A x ^ 2 ≤
      (∫ s : E1, chi1 s ^ 2) * (∫ s : E1, K (x, s) ^ 2) := by
    have hKslice : MemLp (fun s : E1 => K (x, s)) 2 volume :=
      (hK0.aux_memW0_slice x).memLp (by norm_num)
    have hholder := aux_abs_integral_mul_le_holder volume
      (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
      chi1 (fun s : E1 => K (x, s)) (by simpa using hchi1) (by simpa using hKslice)
    have hholder' : |A x| ≤
        Real.sqrt (∫ s : E1, chi1 s ^ 2) *
          Real.sqrt (∫ s : E1, K (x, s) ^ 2) := by
      simpa [A, Real.sqrt_eq_rpow] using hholder
    have hsq := aux_weightedCauchySchwarz_square_bound hCnonneg (hBnonneg x) hholder'
    simpa [sq_abs] using hsq
  have hleft : Integrable (fun x : E => A x ^ 2) := hA.integrable_sq
  have hmain : (∫ x : E, A x ^ 2) ≤
      ∫ x : E, (∫ s : E1, chi1 s ^ 2) * (∫ s : E1, K (x, s) ^ 2) := by
    exact integral_mono hleft (hB.const_mul _) hpoint
  have hsplit : (∫ x : E, (∫ s : E1, chi1 s ^ 2) *
      (∫ s : E1, K (x, s) ^ 2)) =
      (∫ s : E1, chi1 s ^ 2) * (∫ z : E × E1, K z ^ 2) := by
    rw [integral_const_mul]
    simpa only [Measure.volume_eq_prod] using
      congrArg (fun r => (∫ s : E1, chi1 s ^ 2) * r)
        (integral_prod (fun z : E × E1 => K z ^ 2) hKsq).symm
  calc
    (∫ x : E, A x ^ 2) ≤
        ∫ x : E, (∫ s : E1, chi1 s ^ 2) * (∫ s : E1, K (x, s) ^ 2) := hmain
    _ = (∫ s : E1, chi1 s ^ 2) * (∫ z : E × E1, K z ^ 2) := hsplit
    _ = (∫ s : ℝ, chi s ^ 2) * (∫ z : E × E1, K z ^ 2) := by
      rw [← aux_normASum_E1_integral_eq_real (fun s => chi s ^ 2)]
end Auto
