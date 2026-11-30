-- Prove2me | solution 1 for GlobalTheory.SchwartzPettis.iter_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:14.382078+00:00
-- url     : https://prove2.me/submissions/d6e50dce-47ab-4722-9ec8-a98ed11f28b3

import Mathlib
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Theorems.hex_60.hex_56.Thm_Formalism_FourierDecayAlt_P_Ux10_aesm_fderiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchwartzPettis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {T : Type} [MeasurableSpace T] {μ : Measure T}
namespace GlobalTheory.SchwartzPettis
theorem _root_.solution (f : T → 𝓢(V, ℂ)) (hm : ∀ y, AEStronglyMeasurable (fun t => f t y) μ)
    (hb : ∀ n, ∃ b : T → ℝ, Integrable b μ ∧ ∀ t, SchwartzMap.seminorm ℂ 0 n (f t) ≤ b t) (n : ℕ) :
    (∀ x, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (f t) x) μ) ∧
    (∀ x, iteratedFDeriv ℝ n (fun y => ∫ t, f t y ∂μ) x = ∫ t, iteratedFDeriv ℝ n (f t) x ∂μ) ∧
    Differentiable ℝ (iteratedFDeriv ℝ n (fun y => ∫ t, f t y ∂μ)) := by
  choose b hbi hb using hb
  have hbd : ∀ n t x, ‖iteratedFDeriv ℝ n (f t) x‖ ≤ b n t := fun n t x =>
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (f t) n x).trans (hb n t)
  have hd : ∀ n t, Differentiable ℝ (iteratedFDeriv ℝ n (f t)) := fun n t =>
    ((f t).smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top n)
  have step : ∀ n, (∀ x, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (f t) x) μ) → ∀ x,
      AEStronglyMeasurable (fun t => fderiv ℝ (iteratedFDeriv ℝ n (f t)) x) μ ∧
      HasFDerivAt (fun y => ∫ t, iteratedFDeriv ℝ n (f t) y ∂μ) (∫ t, fderiv ℝ (iteratedFDeriv ℝ n (f t)) x ∂μ) x := by
    intro n h x
    have h1 := Formalism.FourierDecayAlt.P.Ux10.aesm_fderiv (μ := μ) (x := x) (fun t => hd n t x) (Eventually.of_forall h)
    refine ⟨h1, hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y t => iteratedFDeriv ℝ n (f t) y)
      (F' := fun y t => fderiv ℝ (iteratedFDeriv ℝ n (f t)) y) (bound := b (n + 1)) univ_mem (Eventually.of_forall h)
      ((hbi n).mono' (h x) (Eventually.of_forall fun t => hbd n t x)) h1
      (Eventually.of_forall fun t z _ => ?_) (hbi _) (Eventually.of_forall fun t z _ => (hd n t z).hasFDerivAt)⟩
    rw [norm_fderiv_iteratedFDeriv]
    exact hbd _ t z
  have main : ∀ n, (∀ x, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (f t) x) μ) ∧
      (∀ x, iteratedFDeriv ℝ n (fun y => ∫ t, f t y ∂μ) x = ∫ t, iteratedFDeriv ℝ n (f t) x ∂μ) := by
    intro n
    induction n with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact ⟨fun x => (continuousMultilinearCurryFin0 ℝ V ℂ).symm.continuous.comp_aestronglyMeasurable (hm x),
        fun x => ((continuousMultilinearCurryFin0 ℝ V ℂ).symm.toLinearIsometry.integral_comp_comm _).symm⟩
    | succ n ih =>
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      refine ⟨fun x => (LinearIsometryEquiv.continuous _).comp_aestronglyMeasurable (step n ih.1 x).1, fun x => ?_⟩
      rw [funext ih.2, (step n ih.1 x).2.fderiv]
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ).symm.toLinearIsometry.integral_comp_comm _).symm
  refine ⟨(main n).1, (main n).2, ?_⟩
  rw [funext (main n).2]
  exact fun x => (step n (main n).1 x).2.differentiableAt
end GlobalTheory.SchwartzPettis
