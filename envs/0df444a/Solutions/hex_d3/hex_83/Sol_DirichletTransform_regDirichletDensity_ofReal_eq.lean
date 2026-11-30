-- Prove2me | solution 1 for DirichletTransform.regDirichletDensity_ofReal_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:31:44.004188+00:00
-- url     : https://prove2.me/submissions/70e7e2c7-ad9a-4333-8e99-f9a746b8754d

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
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
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local simp] Complex.mvBeta_ofReal

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (u : ι → ℝ) :
    regDirichletDensity (fun i ↦ (b i : ℂ)) u =
      (dirichletPdfReal b u : ℂ) / Gamma (∑ i, (b i : ℂ)) := by
  by_cases hu : u ∈ stdSimplexInterior
  · rw [regDirichletDensity, Set.indicator_of_mem hu]
    rw [dirichletPdfReal, Set.indicator_of_mem hu]
    have hexp (i : ι) : (b i : ℂ) - 1 = ((b i - 1 : ℝ) : ℂ) := by norm_num
    have hpow (i : ι) : (u i : ℂ) ^ ((b i - 1 : ℝ) : ℂ) =
        (u i ^ (b i - 1) : ℝ) :=
      (Complex.ofReal_cpow (le_of_lt (hu.2 i)) _).symm
    simp_rw [hexp, hpow, Complex.Gamma_ofReal]
    rw [Finset.prod_div_distrib, ← Complex.ofReal_prod, ← Complex.ofReal_prod]
    rw [show Gamma (∑ i, (b i : ℂ)) = (Real.Gamma (∑ i, b i) : ℂ) by
      rw [← Complex.ofReal_sum, Complex.Gamma_ofReal]]
    simp only [Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_div]
    unfold mvRealBeta
    have hprod : (∏ i, Real.Gamma (b i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_of_gt (Real.Gamma_pos_of_pos (hb i))
    have hsum : Real.Gamma (∑ i, b i) ≠ 0 := by
      apply ne_of_gt
      exact Real.Gamma_pos_of_pos
        (Finset.sum_pos (fun i _ ↦ hb i) Finset.univ_nonempty)
    have hprodC : (∏ i, (Real.Gamma (b i) : ℂ)) ≠ 0 := by
      simpa only [← Complex.ofReal_prod, Complex.ofReal_ne_zero] using hprod
    have hsumC : (Real.Gamma (∑ i, b i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsum
    rw [Complex.ofReal_div]
    field_simp [hprodC, hsumC]
  · simp [regDirichletDensity, dirichletPdfReal, hu]
end DirichletTransform
