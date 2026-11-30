-- Prove2me | solution 1 for DirichletTransform.analyticAt_regCarlsonRContinued_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:19:19.415273+00:00
-- url     : https://prove2.me/submissions/2505b17a-33c5-4c7c-8142-2af473650646

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Theorems.hex_fc.hex_eb.Thm_DirichletTransform_analyticOnNhd_regCarlsonRIntegral_exponent_parameters
public import Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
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
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_b7.hex_98.Thm_DirichletTransform_regCarlsonRContinued_eq_addDirichletUnit
public import Theorems.hex_0a.hex_6b.Thm_DirichletTransform_regCarlsonRContinued_eq_integral
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Complex.mvBeta_ofReal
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
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


section
open Complex ProbabilityTheory MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem analyticAt_regCarlsonRContinued_comp_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {b : E → ι → ℂ} {p : E} {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hf : AnalyticAt ℂ f p) (hb : AnalyticAt ℂ b p)
    (hpos : b p ∈ mvBetaConvergent) :
    AnalyticAt ℂ (fun w => regCarlsonRContinued (f w) z hz (b w)) p := by
  let g : E → Option ι → ℂ := fun w i => i.elim (f w) (b w)
  have hg : AnalyticAt ℂ g p := by
    apply analyticAt_pi_iff.mpr
    intro i
    cases i with
    | none => exact hf
    | some i => exact (analyticAt_pi_iff.mp hb) i
  have H := (analyticOnNhd_regCarlsonRIntegral_exponent_parameters hz (g p) hpos).comp hg
  have hevent := hb.continuousAt.tendsto.eventually (isOpen_mvBetaConvergent.mem_nhds hpos)
  apply H.congr
  filter_upwards [hevent] with w hw
  exact (regCarlsonRContinued_eq_integral (f w) hz hw).symm
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {b : E → ι → ℂ} {p : E} {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hf : AnalyticAt ℂ f p) (hb : AnalyticAt ℂ b p) :
    AnalyticAt ℂ (fun w => regCarlsonRContinued (f w) z hz (b w)) p := by
  have lower (n : ι → ℕ) : ∀ (f : E → ℂ) (b : E → ι → ℂ),
      AnalyticAt ℂ f p → AnalyticAt ℂ b p →
      (fun i => b p i + n i) ∈ mvBetaConvergent →
      AnalyticAt ℂ (fun w => regCarlsonRContinued (f w) z hz (b w)) p := by
    induction n using (measure (fun n : ι → ℕ => ∑ i, n i)).wf.induction with
    | h n ih =>
      intro f b hf hb hpos
      by_cases hn : n = 0
      · exact analyticAt_regCarlsonRContinued_comp_of_pos hz hf hb (by simpa [hn] using hpos)
      obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
        simpa only [funext_iff, Pi.zero_apply, not_forall] using hn
      let n' := Function.update n i (n i - 1)
      have hlt : (∑ j, n' j) < ∑ j, n j := by
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hji : j = i <;> simp [n', hji]
        · exact ⟨i, Finset.mem_univ _, by simp [n']; omega⟩
      let b' : E → ι → ℂ := fun w => addDirichletUnit (b w) i
      have hb' : AnalyticAt ℂ b' p := by
        apply analyticAt_pi_iff.mpr
        intro j
        by_cases hji : j = i
        · subst j
          simp only [addDirichletUnit, Function.update_self]
          exact ((analyticAt_pi_iff.mp hb) i).add analyticAt_const
        · simpa only [b', addDirichletUnit, Function.update_of_ne hji] using (analyticAt_pi_iff.mp hb) j
      have hpos' : (fun j => b' p j + n' j) ∈ mvBetaConvergent := by
        have heq : (fun j => b' p j + (n' j : ℂ)) = (fun j => b p j + (n j : ℂ)) := by
          ext j
          by_cases hji : j = i
          · subst j
            simp only [b', addDirichletUnit, n', Function.update_self]
            rw [Nat.cast_sub (by omega : 1 ≤ n i)]
            push_cast
            ring
          · simp [b', addDirichletUnit, n', hji]
        rwa [heq]
      have h₀ := ih n' hlt f b' hf hb' hpos'
      have h₁ := ih n' hlt (fun w => f w - 1) b' (hf.sub analyticAt_const) hb' hpos'
      have hsum : AnalyticAt ℂ (fun w => ∑ j, b w j) p :=
        Finset.analyticAt_fun_sum _ (fun j _ => (analyticAt_pi_iff.mp hb) j)
      have heq : (fun w => regCarlsonRContinued (f w) z hz (b w)) =
          (fun w => ((∑ j, b w j) + f w) * regCarlsonRContinued (f w) z hz (b' w) -
            f w * z i * regCarlsonRContinued (f w - 1) z hz (b' w)) :=
        funext fun w => regCarlsonRContinued_eq_addDirichletUnit (f w) (b w) hz i
      rw [heq]
      exact ((hsum.add hf).mul h₀).sub ((hf.mul analyticAt_const).mul h₁)
  choose n hn using fun i => exists_nat_gt (-(b p i).re)
  apply lower n f b hf hb
  intro i
  change 0 < (b p i + (n i : ℂ)).re
  simp only [add_re, natCast_re]
  linarith [hn i]
end DirichletTransform
