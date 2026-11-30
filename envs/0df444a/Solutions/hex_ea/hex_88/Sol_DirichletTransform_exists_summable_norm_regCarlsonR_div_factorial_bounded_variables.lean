-- Prove2me | solution 1 for DirichletTransform.exists_summable_norm_regCarlsonR_div_factorial_bounded_variables
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:20:14.286733+00:00
-- url     : https://prove2.me/submissions/9704d29e-5864-435d-bf9a-503f6149f6bc

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Theorems.hex_da.hex_22.Thm_DirichletTransform_norm_carlsonRPolynomialNumerator_le
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_c5.hex_b6.Thm_DirichletTransform_norm_invGamma_add_nat_le
public import Theorems.hex_16.hex_74.Thm_DirichletTransform_regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {K : Set (ι → ℂ)} (hK : IsCompact K) {Z : ℝ} (hZ : 0 ≤ Z) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n b, b ∈ K → ∀ z : ι → ℂ, (∑ i, ‖z i‖) ≤ Z →
      ‖(Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b‖ ≤ M n := by
  obtain ⟨B₀, hB₀⟩ := hK.bddAbove_image (continuous_norm.continuousOn)
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hbnd {b : ι → ℂ} (hb : b ∈ K) (i : ι) : ‖b i‖ ≤ B :=
    (norm_le_pi_norm b i).trans ((hB₀ (mem_image_of_mem _ hb)).trans (le_max_left _ _))
  let S := fun b : ι → ℂ => ∑ i, b i
  have hS : Continuous S := by dsimp [S]; fun_prop
  have hDb (n : ℕ) : ∃ D : ℝ, ∀ b ∈ K, ‖(Gamma (S b + n))⁻¹‖ ≤ D := by
    have hc : Continuous (fun b => (Gamma (S b + n))⁻¹) := by
      simpa only [one_div, Function.comp_def, Pi.add_apply] using!
        Complex.differentiable_one_div_Gamma.continuous.comp (hS.add continuous_const)
    obtain ⟨D, hD⟩ := hK.bddAbove_image hc.norm.continuousOn
    exact ⟨D, fun b hb => hD (mem_image_of_mem _ hb)⟩
  choose D hD using hDb
  obtain ⟨m, hm⟩ := exists_nat_gt ((Fintype.card ι : ℝ) * B + 1)
  have hre {b : ι → ℂ} (hb : b ∈ K) : 1 ≤ (S b + m).re := by
    have hn : ‖S b‖ ≤ (Fintype.card ι : ℝ) * B := by
      refine (norm_sum_le _ _).trans ?_
      simpa using (sum_le_sum fun i (_ : i ∈ Finset.univ) => hbnd hb i)
    have hr := neg_le_of_abs_le (abs_re_le_norm (S b))
    simp only [add_re, natCast_re]
    linarith
  have hgamma (k : ℕ) {b : ι → ℂ} (hb : b ∈ K) :
      ‖(Gamma (S b + (k + m)))⁻¹‖ ≤ max (D m) 0 / k.factorial := by
    have H := norm_invGamma_add_nat_le (hre hb) k
    have HD := (hD m b hb).trans (le_max_left (D m) 0)
    simpa only [add_assoc, add_comm, add_left_comm] using
      H.trans (div_le_div_of_nonneg_right HD (by positivity))
  let A := max (D m) 0 * Real.exp (B + m) * Z ^ m
  let M := fun n : ℕ => if n < m then
      (B + n) ^ n / n.factorial * Z ^ n * max (D n) 0
    else A * ((Real.exp 1 * Z) ^ (n - m) / (n - m).factorial)
  have hM : Summable M := by
    apply (summable_nat_add_iff m).mp
    have H := (Real.summable_pow_div_factorial (Real.exp 1 * Z)).mul_left A
    simpa [M, Nat.not_lt.mpr (Nat.le_add_left m _)] using H
  refine ⟨M, hM, ?_⟩
  intro n b hb z hz
  have hraw : ‖(n.factorial : ℂ)⁻¹ * regCarlsonR n z b‖ ≤
      (B + n) ^ n / n.factorial * Z ^ n * ‖(Gamma (S b + n))⁻¹‖ := by
    have H := norm_carlsonRPolynomialNumerator_le n b z hB (hbnd hb)
    have H' : ‖carlsonRPolynomialNumerator n b z‖ ≤ (B + n) ^ n * Z ^ n :=
      H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz n) (by positivity))
    change ‖(n.factorial : ℂ)⁻¹ * regCarlsonRPolynomial n b z‖ ≤ _
    rw [regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (n.factorial : ℝ)⁻¹ * (((B + n) ^ n * Z ^ n) * ‖(Gamma (S b + n))⁻¹‖) := by
        gcongr
      _ = _ := by ring
  by_cases hnm : n < m
  · exact hraw.trans (by dsimp [M]; rw [if_pos hnm]; gcongr; exact (hD n b hb).trans (le_max_left _ _))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hnm)
  rw [Nat.add_comm m k] at hraw ⊢
  have hpow := Real.pow_div_factorial_le_exp (B + (k + m : ℕ)) (by positivity) (k + m)
  have hexp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    simp [← Real.exp_nat_mul]
  calc
    _ ≤ (B + (k + m : ℕ)) ^ (k + m) / (k + m).factorial * Z ^ (k + m) *
        ‖(Gamma (S b + (k + m)))⁻¹‖ := by simpa only [Nat.cast_add] using hraw
    _ ≤ Real.exp (B + (k + m : ℕ)) * Z ^ (k + m) * (max (D m) 0 / k.factorial) := by
      gcongr
      exact hgamma k hb
    _ = M (k + m) := by
      simp only [M, Nat.not_lt.mpr (Nat.le_add_left m k), if_false, Nat.add_sub_cancel_right,
        A, Nat.cast_add, pow_add, Real.exp_add, hexp, mul_pow]
      ring
end DirichletTransform
