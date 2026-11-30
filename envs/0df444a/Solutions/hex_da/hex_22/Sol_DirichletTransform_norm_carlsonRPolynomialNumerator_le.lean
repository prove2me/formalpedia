-- Prove2me | solution 1 for DirichletTransform.norm_carlsonRPolynomialNumerator_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:13:46.804474+00:00
-- url     : https://prove2.me/submissions/3c2e2c62-6570-41e9-85ae-fad4f2486f27

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Theorems.hex_c9.hex_d2.Thm_Complex_norm_ascPochhammer_eval_le
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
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
public import Theorems.hex_dc.hex_b8.Thm_DirichletTransform_coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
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
theorem _root_.solution (n : ℕ) (b z : ι → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) :
    ‖carlsonRPolynomialNumerator n b z‖ ≤
      (B + n) ^ n * (∑ i, ‖z i‖) ^ n := by
  classical
  rw [carlsonRPolynomialNumerator]
  have hdeg {m : ι →₀ ℕ} (hm : m ∈ (carlsonPowerPolynomial n z).support) :
      m.sum (fun _ e ↦ e) = n := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hm)
      (coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne n z m hne)
  have hpoch {m : ι →₀ ℕ} (hm : m ∈ (carlsonPowerPolynomial n z).support) :
      ‖∏ i, (ascPochhammer ℂ (m i)).eval (b i)‖ ≤ (B + n) ^ n := by
    have hmi : ∀ i, m i ≤ n := fun i => by
      have hle := Finset.single_le_sum (s := univ) (f := fun j : ι => m j)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      have hsum : ∑ j, m j = m.sum (fun _ e ↦ e) := by
        simpa using
          (Finsupp.sum_of_support_subset m (subset_univ m.support)
            (fun _ e ↦ e) (fun _ _ ↦ rfl)).symm
      simpa [hsum, hdeg hm] using hle
    refine (Complex.norm_prod univ _).trans_le ?_
    have hpt : ∀ i ∈ (univ : Finset ι),
        ‖(ascPochhammer ℂ (m i)).eval (b i)‖ ≤ (B + n) ^ m i :=
      fun i _ => (norm_ascPochhammer_eval_le (b i) (m i) hB (hb i)).trans <|
        pow_le_pow_left₀ (by positivity)
          (by gcongr; exact_mod_cast hmi i) _
    refine (prod_le_prod (fun _ _ => norm_nonneg _) hpt).trans ?_
    rw [prod_pow_eq_pow_sum]
    have hsum : ∑ j, m j = n := by
      have := Finsupp.sum_of_support_subset m (subset_univ m.support)
        (fun _ e ↦ e) (fun _ _ ↦ rfl)
      simpa using this.symm.trans (hdeg hm)
    simp [hsum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ (carlsonPowerPolynomial n z).support,
      ‖(m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e) *
          ∏ i, (ascPochhammer ℂ (m i)).eval (b i)‖ ≤
        (B + n) ^ n * ((m.multinomial : ℝ) * ∏ i, ‖z i‖ ^ m i) := by
    intro m hm
    have hzprod : ‖m.prod (fun i e ↦ z i ^ e)‖ = ∏ i, ‖z i‖ ^ m i := by
      rw [Finsupp.prod_of_support_subset m (subset_univ _) (fun i e ↦ z i ^ e) (by simp)]
      simp [norm_pow]
    calc
      ‖(m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e) *
            ∏ i, (ascPochhammer ℂ (m i)).eval (b i)‖ =
          (m.multinomial : ℝ) * ‖m.prod (fun i e ↦ z i ^ e)‖ *
            ‖∏ i, (ascPochhammer ℂ (m i)).eval (b i)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_natCast]
      _ = (m.multinomial : ℝ) * (∏ i, ‖z i‖ ^ m i) *
            ‖∏ i, (ascPochhammer ℂ (m i)).eval (b i)‖ := by rw [hzprod]
      _ ≤ (m.multinomial : ℝ) * (∏ i, ‖z i‖ ^ m i) * (B + n) ^ n := by
        gcongr
        exact hpoch hm
      _ = (B + n) ^ n * ((m.multinomial : ℝ) * ∏ i, ‖z i‖ ^ m i) := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  gcongr
  have hinj : InjOn (fun m : ι →₀ ℕ => (m : ι → ℕ))
      (carlsonPowerPolynomial n z).support := by
    intro x _ y _ hxy
    exact DFunLike.coe_injective hxy
  have himage :
      ((carlsonPowerPolynomial n z).support.image fun m : ι →₀ ℕ => (m : ι → ℕ)) ⊆
        piAntidiag univ n := by
    intro g hg
    rcases mem_image.mp hg with ⟨m, hm, rfl⟩
    refine mem_piAntidiag.mpr ⟨?_, fun _ _ => mem_univ _⟩
    have : univ.sum (m : ι → ℕ) = m.sum (fun _ e ↦ e) := by
      simpa using
        (Finsupp.sum_of_support_subset m (subset_univ m.support)
          (fun _ e ↦ e) (fun _ _ ↦ rfl)).symm
    exact this.trans (hdeg hm)
  have hsum :
      ∑ m ∈ (carlsonPowerPolynomial n z).support,
          (m.multinomial : ℝ) * ∏ i, ‖z i‖ ^ m i =
        ∑ g ∈ (carlsonPowerPolynomial n z).support.image fun m : ι →₀ ℕ => (m : ι → ℕ),
          (Nat.multinomial univ g : ℝ) * ∏ i, ‖z i‖ ^ g i := by
    rw [sum_image hinj]
    refine sum_congr rfl fun m hm => ?_
    congr 1
    exact_mod_cast (Finsupp.multinomial_of_support_subset (subset_univ _)).symm
  rw [hsum]
  refine (sum_le_sum_of_subset_of_nonneg himage fun _ _ _ => by positivity).trans_eq ?_
  exact (sum_pow_eq_sum_piAntidiag univ (fun i => ‖z i‖) n).symm
end DirichletTransform
