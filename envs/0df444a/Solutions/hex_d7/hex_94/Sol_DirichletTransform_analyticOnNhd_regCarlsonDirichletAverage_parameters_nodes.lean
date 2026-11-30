-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonDirichletAverage_parameters_nodes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:25:37.005959+00:00
-- url     : https://prove2.me/submissions/d66e7dd2-e113-4e99-a41f-4492fe366163

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_2a.hex_54.Def_Dirichlet_Average_Associated_Analytic
public import Theorems.hex_3a.hex_c6.Thm_DirichletTransform_analyticOnNhd_regCarlsonDirichletAverage_nodes
public import Theorems.hex_96.hex_d9.Thm_DirichletTransform_locallyBounded_regCarlsonDirichletAverage_parameters_nodes
public import Theorems.hex_42.hex_c4.Thm_AnalyticOnNhd_analyticAt_update
public import Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_da.hex_43.Thm_ProbabilityTheory_regDirichletIntegral_analyticOn
public import Theorems.hex_21.hex_4e.Thm_SeveralComplexVariables_analyticOnNhd_of_separately_analytic_locally_bounded
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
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
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) :
    AnalyticOnNhd ℂ
      (fun p : (ι → ℂ) × (ι → ℂ) => regCarlsonDirichletAverage p.1 p.2 f)
      {p | p.1 ∈ mvBetaConvergent ∧ Set.range p.2 ⊆ Ω} := by
  classical
  let L := ContinuousLinearEquiv.sumPiEquivProdPi ℂ ι ι (fun _ => ℂ)
  have hLapply (q : (ι ⊕ ι) → ℂ) : L q = ((fun i => q (.inl i)), (fun i => q (.inr i))) := rfl
  let U : Set ((ι ⊕ ι) → ℂ) := {q | (L q).1 ∈ mvBetaConvergent ∧ Set.range (L q).2 ⊆ Ω}
  let G : ((ι ⊕ ι) → ℂ) → ℂ := fun q => regCarlsonDirichletAverage (L q).1 (L q).2 f
  have hU : IsOpen U := by
    have hzopen : IsOpen {z : ι → ℂ | Set.range z ⊆ Ω} := by
      simp only [Set.range_subset_iff, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => hΩopen.preimage (continuous_apply i)
    exact (isOpen_mvBetaConvergent.preimage (continuous_fst.comp L.continuous)).inter
      (hzopen.preimage (continuous_snd.comp L.continuous))
  have hG : AnalyticOnNhd ℂ G U := by
    apply SeveralComplexVariables.analyticOnNhd_of_separately_analytic_locally_bounded hU
    · intro q hq k
      have hupdate (v : ι → ℂ) (i : ι) (w : ℂ) :
          Function.update v i w = fun j => if j = i then w else v j := by
        funext j
        simp only [Function.update_apply]
      cases k with
      | inl i =>
        have hcont : ContinuousOn (fun u => f (carlsonAffineForm (L q).2 u)) (Convexity.StdSimplex.coordinateSet ℝ ι) :=
          hf.continuousOn.comp (continuous_carlsonAffineForm _).continuousOn
            (fun u hu => convexHull_min hq.2 hΩconv (carlsonAffineForm_mem_convexHull _ hu))
        have H := (isOpen_mvBetaConvergent.analyticOn_iff_analyticOnNhd.mp
          (regDirichletIntegral_analyticOn hcont)).analyticAt_update hq.1 i
        change AnalyticAt ℂ (fun w => regCarlsonDirichletAverage
          (Function.update (fun j => q (.inl j)) i w) (fun j => q (.inr j)) f) (q (.inl i)) at H
        dsimp only [G]
        simp only [hLapply]
        simpa only [hupdate, Function.update_apply, Sum.inl.injEq, reduceCtorEq, if_false] using! H
      | inr i =>
        have H := (analyticOnNhd_regCarlsonDirichletAverage_nodes hΩopen hΩconv hf hq.1).analyticAt_update
          hq.2 i
        change AnalyticAt ℂ (fun w => regCarlsonDirichletAverage
          (fun j => q (.inl j)) (Function.update (fun j => q (.inr j)) i w) f) (q (.inr i)) at H
        dsimp only [G]
        simp only [hLapply]
        simpa only [hupdate, Function.update_apply, Sum.inr.injEq, reduceCtorEq, if_false] using! H
    · intro q hq
      obtain ⟨M, hM⟩ := locallyBounded_regCarlsonDirichletAverage_parameters_nodes
        hΩopen hΩconv hf.continuousOn hq.1 hq.2
      exact ⟨M, L.continuous.continuousAt.tendsto.eventually hM⟩
  intro p hp
  have hmem : L.symm p ∈ U := by simpa [U] using hp
  have H := (hG _ hmem).comp_of_eq (L.symm.analyticAt p) rfl
  simpa [G] using! H
end DirichletTransform
