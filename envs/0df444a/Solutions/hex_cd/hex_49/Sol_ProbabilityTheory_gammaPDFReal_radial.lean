-- Prove2me | solution 1 for ProbabilityTheory.gammaPDFReal_radial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:35.501616+00:00
-- url     : https://prove2.me/submissions/70b2b38b-9633-4956-98a6-993a87ef73ac

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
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
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution [Nonempty ι] {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {u : ι → ℝ} (hu : u ∈ stdSimplexInterior) :
    t ^ (Fintype.card ι - 1) * (∏ i, gammaPDFReal (b i) r (t * u i)) =
      gammaPDFReal (∑ i, b i) r t * dirichletPdfReal b u := by
  have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have hG : Gamma (∑ i, b i) ≠ 0 := (Gamma_pos_of_pos hB).ne'
  have hterm (i : ι) : gammaPDFReal (b i) r (t * u i) =
      (r ^ b i / Gamma (b i)) * t ^ (b i - 1) * u i ^ (b i - 1) *
        exp (-(r * t) * u i) := by
    rw [gammaPDFReal, if_pos (mul_pos ht (hu.2 i)).le, mul_rpow ht.le (hu.2 i).le]
    congr 1
    · ring
    · congr 1; ring
  have hsum : ∑ i, -(r * t) * u i = -(r * t) := by
    rw [← Finset.mul_sum, hu.1.2, mul_one]
  have hexp : t ^ (Fintype.card ι - 1) * t ^ (∑ i, (b i - 1)) =
      t ^ ((∑ i, b i) - 1) := by
    rw [← rpow_natCast, ← rpow_add ht]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Nat.cast_sub (Nat.succ_le_iff.mpr Fintype.card_pos)]
    simp
  simp_rw [hterm, Finset.prod_mul_distrib]
  rw [Finset.prod_div_distrib, ← rpow_sum_of_pos hr, ← rpow_sum_of_pos ht,
    ← exp_sum, hsum]
  rw [gammaPDFReal, if_pos ht.le, dirichletPdfReal, Set.indicator_of_mem hu, mvRealBeta]
  have hGp : (∏ i, Gamma (b i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (Gamma_pos_of_pos (hb i)).ne')
  calc
    _ = (r ^ (∑ i, b i) / ∏ i, Gamma (b i)) *
        (t ^ (Fintype.card ι - 1) * t ^ (∑ i, (b i - 1))) *
        (∏ i, u i ^ (b i - 1)) * exp (-(r * t)) := by ring
    _ = _ := by rw [hexp]; field_simp
end ProbabilityTheory
