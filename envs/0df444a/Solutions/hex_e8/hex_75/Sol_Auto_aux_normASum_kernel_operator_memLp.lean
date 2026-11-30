-- Prove2me | solution 1 for Auto.aux_normASum_kernel_operator_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:37:37.677296+00:00
-- url     : https://prove2.me/submissions/dca58272-338f-44db-b804-6a52b41cfb90

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_7a.hex_dd.Thm_Auto_aux_normASum_E1_to_real_measurePreserving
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
    MemLp (fun x : EuclideanSpace ℝ (Fin n) =>
      ∫ s : EuclideanSpace ℝ (Fin 1), chi (s 0) * K (x, s)) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let E1 := EuclideanSpace ℝ (Fin 1)
  let chi1 : E1 → ℝ := fun s => chi (s 0)
  let A : E → ℝ := fun x => ∫ s : E1, chi1 s * K (x, s)
  have hchi1 : MemLp chi1 2 volume := by
    have h := hchi.comp_measurePreserving aux_normASum_E1_to_real_measurePreserving
    simpa [chi1, Function.comp_def] using h
  have hKmeas : AEStronglyMeasurable K ((volume : Measure E).prod (volume : Measure E1)) := by
    simpa only [Measure.volume_eq_prod] using hK2.1
  have hAmeas : AEStronglyMeasurable A volume := by
    have hprod : AEStronglyMeasurable (fun z : E × E1 => chi1 z.2 * K z)
        ((volume : Measure E).prod (volume : Measure E1)) :=
      (hchi1.1.comp_snd.mul hKmeas)
    simpa [A, chi1] using hprod.integral_prod_right'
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
  apply (memLp_two_iff_integrable_sq hAmeas).mpr
  refine (hB.const_mul (∫ s : E1, chi1 s ^ 2)).mono' (hAmeas.pow 2) ?_
  filter_upwards [] with x
  change |A x ^ 2| ≤ (∫ s : E1, chi1 s ^ 2) * ∫ s : E1, K (x, s) ^ 2
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hpoint x
end Auto
