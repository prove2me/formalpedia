-- Prove2me | solution 1 for DirichletTransform.carlson_simplex_integral_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:38:13.644133+00:00
-- url     : https://prove2.me/submissions/c6884d04-b2de-4cea-bad0-ceea69f4797a

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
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
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_b5.hex_33.Thm_MeasureTheory_continuous_finSimplexPoint
public import Theorems.hex_a7.hex_96.Thm_MeasureTheory_finSimplexPoint_mem
public import Theorems.hex_07.hex_b4.Thm_MeasureTheory_integral_posSimplexFin_snoc
public import Theorems.hex_ec.hex_0d.Thm_MeasureTheory_isCompact_posSimplexFin_one
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_86.hex_79.Thm_measurableSet_posSimplexFin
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
set_option autoImplicit true
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonNewtonTaylor
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma carlsonAffineForm_finSimplexPoint_snoc (z : Fin n → ℂ) (x : ℂ) (v : Fin n → ℝ) :
    carlsonAffineForm (Fin.snoc z x) (finSimplexPoint v) =
      (∑ k, (v k : ℂ) * z k) + ((1 - ∑ k, v k : ℝ) : ℂ) * x := by
  simp [carlsonAffineForm, finSimplexPoint, Fin.sum_univ_castSucc]
private lemma carlsonAffineForm_finSimplexPoint_snoc_snoc
    (z : Fin n → ℂ) (x y : ℂ) (v : Fin n → ℝ) (t : ℝ) :
    carlsonAffineForm (Fin.snoc (Fin.snoc z x) y) (finSimplexPoint (Fin.snoc v t)) =
      carlsonAffineForm (Fin.snoc z y) (finSimplexPoint v) + (t : ℂ) * (x - y) := by
  simp [carlsonAffineForm_finSimplexPoint_snoc, Fin.sum_univ_castSucc]
  ring
private lemma continuousOn_carlson_finSimplex
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : ContinuousOn f Ω)
    {z : Fin (n + 1) → ℂ} (hz : Set.range z ⊆ Ω) :
    ContinuousOn (fun v => f (carlsonAffineForm z (finSimplexPoint v))) (posSimplexFin n 1) :=
  hf.comp ((continuous_carlsonAffineForm z).comp continuous_finSimplexPoint).continuousOn
    (fun _ hv => convexHull_min hz hΩconv
      (carlsonAffineForm_mem_convexHull z (finSimplexPoint_mem hv)))
private lemma range_snoc_subset {Ω : Set ℂ} {z : Fin n → ℂ}
    (hz : Set.range z ⊆ Ω) {x : ℂ} (hx : x ∈ Ω) : Set.range (Fin.snoc z x) ⊆ Ω := by
  rintro _ ⟨k, rfl⟩
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simpa using hx
  · simpa using hz ⟨l, rfl⟩
end DirichletTransform
end CarlsonNewtonTaylor
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    (z : Fin n → ℂ) (hz : Set.range z ⊆ Ω) {x y : ℂ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (∫ v in posSimplexFin n 1, f (carlsonAffineForm (Fin.snoc z x) (finSimplexPoint v))) -
      (∫ v in posSimplexFin n 1, f (carlsonAffineForm (Fin.snoc z y) (finSimplexPoint v))) =
      (x - y) * ∫ v in posSimplexFin (n + 1) 1,
        deriv f (carlsonAffineForm (Fin.snoc (Fin.snoc z x) y) (finSimplexPoint v)) := by
  have hzx := range_snoc_subset hz hx
  have hzy := range_snoc_subset hz hy
  have hzxy := range_snoc_subset hzx hy
  have hcx := continuousOn_carlson_finSimplex hΩconv hf.continuousOn hzx
  have hcy := continuousOn_carlson_finSimplex hΩconv hf.continuousOn hzy
  have hcd := continuousOn_carlson_finSimplex hΩconv hf.deriv.continuousOn hzxy
  have hix := hcx.integrableOn_compact (μ := volume) (isCompact_posSimplexFin_one n)
  have hiy := hcy.integrableOn_compact (μ := volume) (isCompact_posSimplexFin_one n)
  have hid : IntegrableOn (fun v => (x - y) *
      deriv f (carlsonAffineForm (Fin.snoc (Fin.snoc z x) y) (finSimplexPoint v)))
      (posSimplexFin (n + 1) 1) :=
    (continuousOn_const (c := x - y) |>.mul hcd).integrableOn_compact
      (isCompact_posSimplexFin_one (n + 1))
  rw [← integral_sub hix hiy, ← integral_const_mul,
    integral_posSimplexFin_snoc _ hid]
  apply setIntegral_congr_fun (measurableSet_posSimplexFin _ _)
  intro v hv
  dsimp only
  let r : ℝ := 1 - ∑ k, v k
  have hr : 0 ≤ r := sub_nonneg.mpr hv.2
  let A : ℂ := carlsonAffineForm (Fin.snoc z y) (finSimplexPoint v)
  have hmem {t : ℝ} (ht : t ∈ Set.Icc 0 r) : A + (t : ℂ) * (x - y) ∈ Ω := by
    rw [← carlsonAffineForm_finSimplexPoint_snoc_snoc]
    apply convexHull_min hzxy hΩconv
    apply carlsonAffineForm_mem_convexHull _ (finSimplexPoint_mem ?_)
    constructor
    · intro k
      refine Fin.lastCases ?_ (fun l => ?_) k <;> simp [hv.1, ht.1]
    · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      dsimp [r] at ht
      linarith [ht.2]
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
      HasDerivAt (fun t : ℝ => f (A + (t : ℂ) * (x - y)))
        ((x - y) * deriv f (A + (t : ℂ) * (x - y))) t := by
    have hline : HasDerivAt (fun t : ℝ => A + (t : ℂ) * (x - y)) (x - y) t := by
      simpa using! ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (x - y)).const_add A
    simpa [mul_comm] using! ((hf _ (hmem ht)).differentiableAt.hasDerivAt.comp t hline)
  have hint : IntervalIntegrable (fun t : ℝ => (x - y) * deriv f (A + (t : ℂ) * (x - y)))
      volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr]
    exact continuousOn_const.mul (hf.deriv.continuousOn.comp (by fun_prop) (fun t ht => hmem ht))
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa [Set.uIcc_of_le hr] using ht)) hint
  rw [intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc] at H
  simp only [carlsonAffineForm_finSimplexPoint_snoc_snoc]
  change f (carlsonAffineForm (Fin.snoc z x) (finSimplexPoint v)) - f A = _
  rw [H]
  simp only [ofReal_zero, zero_mul, add_zero]
  congr 2
  simp only [A, r, carlsonAffineForm_finSimplexPoint_snoc]
  ring
end DirichletTransform
