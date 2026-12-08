-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_optimal_barrier_verification_data
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:29:17.761809+00:00
-- url     : https://prove2.me/submissions/ad2a323d-80a2-465d-b8f1-9ebabb9a7085
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_51.hex_5d.Thm_LoeffenRenaud2010_Bridges_actual_scale_positive_derivative
import Theorems.hex_38.hex_01.Thm_LoeffenRenaud2010_Bridges_log_convex_compact_lipschitz
import Theorems.hex_15.hex_cc.Thm_LoeffenRenaud2010_Bridges_actual_raw_barrier_regularity
import Theorems.hex_77.hex_32.Thm_LoeffenRenaud2010_Bridges_actual_clipped_barrier_regularity
import Theorems.hex_0a.hex_7b.Thm_LoeffenRenaud2010_Bridges_actual_affine_exterior_generator_integrable
import Theorems.hex_f4.hex_d9.Thm_LoeffenRenaud2010_Bridges_actual_barrier_candidate_hjb
import Theorems.hex_a1.hex_a2.Thm_LoeffenRenaud2010_Bridges_actual_raw_barrier_harmonic
import Theorems.hex_97.hex_d6.Thm_LoeffenRenaud2010_Bridges_actual_finite_mean_integrable_and_unbounded_standing
import Theorems.hex_64.hex_97.Thm_LoeffenRenaud2010_Bridges_extended_generator_agrees_on_integrable_jump_residual
import Theorems.hex_f5.hex_96.Thm_AvramDividend_Classical_scaleFunction_contDiffOn_two_of_sigma_pos
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hC : ContDiffOn ℝ 1 W (Ioi 0))
    (hLog : LoeffenRenaud2010.LogConvex (deriv W)) (S K b : ℝ) (hb : 0 ≤ b) :
    let m := LoeffenRenaud2010.meanRate X
    let B := LoeffenRenaud2010.base W q m S K
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    (∀ t ≥ 0, LoeffenRenaud2010.F W q m S K t ≤ LoeffenRenaud2010.F W q m S K b) →
    AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi b) →
    (∀ x > 0, X.GeneratorIntegrable W x ∧ X.generator W x-q*W x=0 ∧
      X.GeneratorIntegrable B x ∧ X.generator B x-q*B x=0) →
    (∀ x < 0, v x=S+K*x) ∧ ContinuousOn v (Ici 0) ∧ ContDiffOn ℝ 1 v (Ioi 0) ∧
    LoeffenRenaud2010.LocallyLipschitzDerivative v ∧
    (∀ x > 0, 1 ≤ deriv v x ∧ LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ)) := by
  let m := LoeffenRenaud2010.meanRate X
  let B := LoeffenRenaud2010.base W q m S K
  let v := LoeffenRenaud2010.barrierValue W q m S K b
  let F := LoeffenRenaud2010.F W q m S K
  change (∀ t ≥ 0, F t ≤ F b) → AntitoneOn F (Ioi b) →
    (∀ x > 0, X.GeneratorIntegrable W x ∧ X.generator W x-q*W x=0 ∧
      X.GeneratorIntegrable B x ∧ X.generator B x-q*B x=0) →
    (∀ x < 0, v x=S+K*x) ∧ ContinuousOn v (Ici 0) ∧ ContDiffOn ℝ 1 v (Ioi 0) ∧
    LoeffenRenaud2010.LocallyLipschitzDerivative v ∧
    (∀ x > 0, 1 ≤ deriv v x ∧ LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ))
  intro hmax hanti hH
  have hWm : Monotone W := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · exact hW.2.2.2.1 hu (hu.trans huv) huv
    · rw [hW.1 u (lt_of_not_ge hu)]
      by_cases hv : 0 ≤ v
      · exact hW.2.1 v hv
      · rw [hW.1 v (lt_of_not_ge hv)]
  have hW0 (u : ℝ) : 0 ≤ W u := by
    by_cases hu : 0 ≤ u
    · exact hW.2.1 u hu
    · rw [hW.1 u (lt_of_not_ge hu)]
  have hP := LoeffenRenaud2010.Bridges.actual_scale_positive_derivative X hX q hq W hW hm hC
  have hL : LoeffenRenaud2010.LocallyLipschitzDerivative W :=
    LoeffenRenaud2010.Bridges.log_convex_compact_lipschitz (deriv W) hLog
      (hC.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))
  obtain ⟨hBC,hB2,_⟩ := LoeffenRenaud2010.Bridges.actual_raw_barrier_regularity W q m S K hWm hW0 hW.1
    hW.2.2.1 hC hL
  obtain ⟨hvC,hvC1,hvL⟩ := LoeffenRenaud2010.Bridges.actual_clipped_barrier_regularity W q m S K b hb hWm
    hW0 hW.1 hW.2.2.1 hC hP hL
  have hneg (x : ℝ) (hx : x < 0) : v x=S+K*x := if_pos hx
  have hvi := LoeffenRenaud2010.Bridges.actual_affine_exterior_generator_integrable X hm v S K hneg hvC hvC1 hvL
  have hW2 (h : X.σ ≠ 0) : ContDiffOn ℝ 2 W (Ioi 0) := by
    have hnbv : ¬ X.BoundedVariation := fun H => h H.1
    have hS := (LoeffenRenaud2010.Bridges.actual_finite_mean_integrable_and_unbounded_standing X hm).2 hX hnbv
    have hσ : 0 < X.σ := lt_of_le_of_ne X.σ_nonneg h.symm
    exact AvramDividend.Classical.scaleFunction_contDiffOn_two_of_sigma_pos X hS q hq W hW hσ
  have hG := LoeffenRenaud2010.Bridges.actual_raw_barrier_harmonic X q W B hC hB2 hW2
    (fun x hx => ⟨(hH x hx).1,(hH x hx).2.1⟩) (fun x hx => (hH x hx).2.2)
  have hg2 (h : X.σ ≠ 0) (c x : ℝ) (hx : 0 < x) :
      DifferentiableAt ℝ (deriv (fun t => B t+F c*W t)) x := by
    have h2 : ContDiffOn ℝ 2 (fun t => B t+F c*W t) (Ioi 0) :=
      hB2.add (contDiffOn_const.mul (hW2 h))
    have hh := h2.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)
    exact (hh.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hd (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ W t :=
    (hC.differentiableOn (by norm_num) t ht).differentiableAt (Ioi_mem_nhds ht)
  have hJB := LoeffenRenaud2010.Bridges.actual_barrier_candidate_hjb X q m S K b hq.le W hb hW.2.2.1
    hW.1 hWm (hW0 b) hd hP hBC hmax hanti hvi (fun c x hx => hG (F c) x hx) hg2
  refine ⟨hneg,hvC,hvC1,hvL,fun x hx => ?_⟩
  have H := hJB x hx
  have hh := LoeffenRenaud2010.Bridges.extended_generator_agrees_on_integrable_jump_residual X v x (hvi x hx)
  refine ⟨H.1,hh.1,?_⟩
  rw [hh.2]
  exact_mod_cast sub_nonpos.mp H.2
