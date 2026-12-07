-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.actual_reflected_levy_model
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:19:08.449635+00:00
-- url     : https://prove2.me/submissions/f6590495-7eda-44f1-bd76-39509ca12d79

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_4e.hex_d3.Thm_Kyprianou_Ch10_Bridges_reflected_triplet_matches_chapter_ten_mechanism
import Theorems.hex_7e.hex_04.Thm_Kyprianou_Ch10_Bridges_reflected_stationary_independent_increments

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (x : ℝ) :
    ∃ (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy (X.law x) F),
      (∀ t, F t = levyNaturalPast X t) ∧
      (∀ t w, L.X t w = X.path 0 w - X.path t w) ∧
      (∀ θ : Time, L.ψ (θ : ℝ) = Mechanism.psi T θ) := by
  letI := X.probability x
  obtain ⟨hmono,hmeas,hcoord⟩ := Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X
  let F : Filtration Time m := ⟨levyNaturalPast X, hmono, hmeas⟩
  obtain ⟨hν0,hνi,hψ⟩ := Kyprianou.Ch10.Bridges.reflected_triplet_matches_chapter_ten_mechanism T hk
  let Z := fun r w => X.path 0 w - X.path r w
  have hLeft (w : Ω) (t : Time) (ht : 0 < t) :
      Tendsto (fun s => Z s w) (nhdsWithin t (Iio t))
        (nhds (X.path 0 w - X.leftLimit t w)) :=
    tendsto_const_nhds.sub (X.left_limit_correct w t ht)
  let L : AvramDividend.Classical.SpectrallyNegativeLevy (X.law x) F := {
    X := Z
    c := -T.drift
    σ := Real.sqrt (T.gaussianVariance : ℝ)
    ν := T.jumps.map (fun z : Time => -(z : ℝ))
    isProbability := X.probability x
    σ_nonneg := Real.sqrt_nonneg _
    ν_Ici := hν0
    ν_integrable := hνi
    X_zero := fun w => sub_self _
    rightCont := fun w t => tendsto_const_nhds.sub (hX.1 w t)
    leftLim := fun w t ht => ⟨_,hLeft w t ht⟩
    noPosJumps := by
      intro w t l ht hl
      letI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
      rw [tendsto_nhds_unique hl (hLeft w t ht)]
      exact sub_le_sub_left (X.no_negative_jump w t ht) _
    adapted := fun t => (hcoord 0 t zero_le).sub (hcoord t t le_rfl)
    indepIncrements := fun s t hst =>
      (Kyprianou.Ch10.Bridges.reflected_stationary_independent_increments X hX x s t hst).1
    stationaryIncrements := fun s t hst =>
      (Kyprianou.Ch10.Bridges.reflected_stationary_independent_increments X hX x s t hst).2
    laplace := by
      intro t θ hθ
      let θ' := Real.toNNReal θ
      have hθ' : (θ' : ℝ) = θ := Real.coe_toNNReal _ hθ
      have hraw := hL x t θ'
      simp only [ENNReal.coe_lt_top,if_true,hθ'] at hraw
      have hstart : ∀ᵐ w ∂X.law x, X.path 0 w = x := by
        rw [ae_iff]
        change X.law x ({w | X.path 0 w = x}ᶜ) = 0
        rw [measure_compl (measurableSet_eq_fun (X.coordinate_measurable 0) measurable_const)
          (measure_ne_top _ _), X.initial,measure_univ,tsub_self]
      let f := fun w => Real.exp (θ * Z t w)
      have hf : Measurable f := by
        dsimp [f,Z]
        exact Real.continuous_exp.measurable.comp
          (measurable_const.mul ((X.coordinate_measurable 0).sub (X.coordinate_measurable t)))
      have hnon (w : Ω) : 0 ≤ f w := (Real.exp_pos _).le
      have he : (∫⁻ w, ENNReal.ofReal (f w) ∂X.law x) =
          ENNReal.ofReal (Real.exp ((t : ℝ) * Mechanism.psi T θ')) := by
        rw [← hraw]
        apply lintegral_congr_ae
        filter_upwards [hstart] with w hw
        simp only [f,Z,hw]
        congr 2
        ring
      have hi : Integrable f (X.law x) :=
        (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
          (Eventually.of_forall hnon)).mp (by rw [he]; exact ENNReal.ofReal_ne_top)
      refine ⟨hi,?_⟩
      have hInt := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnon)
      rw [he] at hInt
      have H := congrArg ENNReal.toReal hInt
      rw [ENNReal.toReal_ofReal (integral_nonneg (f := f) hnon),
        ENNReal.toReal_ofReal (Real.exp_pos _).le] at H
      rw [← hθ',hψ θ']
      simpa only [hθ',f] using H }
  exact ⟨F,L,fun _ => rfl,fun _ _ => rfl,hψ⟩
