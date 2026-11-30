-- Prove2me | solution 1 for ProbabilityTheory.map_sum_simplexNormalize_pi_gammaMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:06:29.593227+00:00
-- url     : https://prove2.me/submissions/6830de65-f4b2-4314-85c6-c0c83fb26d3b

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
public import Theorems.hex_44.hex_86.Thm_ProbabilityTheory_pi_gammaMeasure_eq_withDensity
public import Theorems.hex_7e.hex_91.Thm_ProbabilityTheory_measurable_simplexNormalize
public import Theorems.hex_e7.hex_04.Thm_ProbabilityTheory_sum_simplexNormalize_smul
public import Theorems.hex_70.hex_47.Thm_ProbabilityTheory_ae_pos_gammaMeasure
public import Theorems.hex_0c.hex_b4.Thm_ProbabilityTheory_gammaPDF_radial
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
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_77.hex_80.Thm_MeasureTheory_lintegral_eq_radial_stdSimplex
public import Theorems.hex_dc.hex_03.Thm_ProbabilityTheory_ae_mem_stdSimplexInterior
public import Theorems.hex_de.hex_5c.Thm_ProbabilityTheory_dirichletMeasure_restrict
public import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_isProbabilityMeasure_dirichletMeasure
public import Theorems.hex_ea.hex_b7.Thm_ProbabilityTheory_measurable_dirichletPdf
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
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local fun_prop] ProbabilityTheory.measurable_simplexNormalize

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution [Nonempty ι] {b : ι → ℝ}
    (hb : b ∈ mvRealBetaDomain) {r : ℝ} (hr : 0 < r) :
    (Measure.pi (fun i => gammaMeasure (b i) r)).map
        (fun x => (∑ i, x i, simplexNormalize x)) =
      (gammaMeasure (∑ i, b i) r).prod (dirichletMeasure b) := by
  have hm : Measurable (fun x : ι → ℝ => (∑ i, x i, simplexNormalize x)) := by fun_prop
  have hp (i : ι) : Measurable (gammaPDF (b i) r) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal (b i) r)
  have hd : Measurable (dirichletPdf b) := measurable_dirichletPdf b
  have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  let : IsProbabilityMeasure (gammaMeasure (∑ i, b i) r) :=
    isProbabilityMeasure_gammaMeasure hB hr
  let : IsProbabilityMeasure (dirichletMeasure b) := isProbabilityMeasure_dirichletMeasure hb
  apply Measure.ext_of_lintegral
  intro g hg
  have hgm : Measurable (fun x : ι → ℝ => g (∑ i, x i, simplexNormalize x)) := hg.comp hm
  rw [lintegral_map hg hm, pi_gammaMeasure_eq_withDensity hb hr,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hgm]
  change (∫⁻ x, (∏ i, gammaPDF (b i) r (x i)) * g (∑ i, x i, simplexNormalize x)) = _
  rw [lintegral_eq_radial_stdSimplex _ (by fun_prop) (by
    intro x hx
    obtain ⟨i, hi⟩ := not_forall.mp hx
    have hz : ∏ j, gammaPDF (b j) r (x j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (gammaPDF_of_neg (lt_of_not_ge hi))
    rw [hz, zero_mul])]
  rw [lintegral_prod _ hg.aemeasurable,
    ← Measure.restrict_eq_self_of_ae_mem (s := Ioi (0 : ℝ))
      (ae_pos_gammaMeasure (∑ i, b i) r)]
  rw [gammaMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _
    (show Measurable (gammaPDF (∑ i, b i) r) from
      ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _))
    (by fun_prop) measurableSet_Ioi]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only [Pi.mul_apply]
  rw [← dirichletMeasure_restrict b, dirichletMeasure,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_dirichletPdf b)
      (show Measurable (fun u => g (t, u)) from hg.comp (measurable_const.prodMk measurable_id))
      (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet]
  rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_mem_stdSimplexInterior (ι := ι)] with u hu
  dsimp only [Pi.mul_apply]
  rw [sum_simplexNormalize_smul ht hu.1]
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
    congrArg (fun z => z * g (t, u)) (gammaPDF_radial hb hr ht hu)
end ProbabilityTheory
