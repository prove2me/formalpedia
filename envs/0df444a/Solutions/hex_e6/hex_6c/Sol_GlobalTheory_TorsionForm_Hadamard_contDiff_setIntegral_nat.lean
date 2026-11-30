-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Hadamard.contDiff_setIntegral_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:22:35.580835+00:00
-- url     : https://prove2.me/submissions/d79343f7-6fb9-4bab-8e1f-790b2b177c26

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecomposition
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm MeasureTheory
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Hadamard
namespace GlobalTheory.TorsionForm.Hadamard
theorem _root_.solution {X P E : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K) {a : X → E} (ha : Continuous a)
    (m : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (Ψ : P × E → F),
      ContDiff ℝ ∞ Ψ → ContDiff ℝ m fun p => ∫ x in K, Ψ (p, a x) ∂μ := by
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (Ψ : P × E → F),
      ContDiff ℝ ∞ Ψ → ∀ p₀, HasFDerivAt (fun p => ∫ x in K, Ψ (p, a x) ∂μ)
        (∫ x in K, (fderiv ℝ Ψ (p₀, a x)).comp (ContinuousLinearMap.inl ℝ P E) ∂μ) p₀ := by
    intro F _ _ _ Ψ hΨ p₀
    have hc : Continuous fun z => (fderiv ℝ Ψ z).comp (ContinuousLinearMap.inl ℝ P E) :=
      (hΨ.continuous_fderiv (by simp)).clm_comp continuous_const
    have : ProperSpace P := FiniteDimensional.proper ℝ P
    obtain ⟨C, hC⟩ := ((isCompact_closedBall p₀ 1).prod (hK.image ha)).exists_bound_of_continuousOn
      hc.continuousOn
    have hi : ∀ p, IntegrableOn (fun x => Ψ (p, a x)) K μ := fun p =>
      (hΨ.continuous.comp (continuous_const.prodMk ha)).continuousOn.integrableOn_compact hK
    have hi' : IntegrableOn (fun x => (fderiv ℝ Ψ (p₀, a x)).comp (ContinuousLinearMap.inl ℝ P E)) K μ :=
      (hc.comp (continuous_const.prodMk ha)).continuousOn.integrableOn_compact hK
    have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.closedBall p₀ 1)
      (F' := fun p x => (fderiv ℝ Ψ (p, a x)).comp (ContinuousLinearMap.inl ℝ P E)) (bound := fun _ => C)
      (Metric.closedBall_mem_nhds _ one_pos) (Filter.Eventually.of_forall fun p => (hi p).1) (hi p₀) hi'.1 ?_
      (integrable_const C) ?_
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx p hp
      exact hC (p, a x) ⟨hp, ⟨x, hx, rfl⟩⟩
    · refine Filter.Eventually.of_forall fun x p _ => ?_
      exact ((hΨ.differentiable (by simp)) (p, a x)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left p (a x))
  induction m with
  | zero =>
    intro F _ _ _ Ψ hΨ
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => (key Ψ hΨ p).continuousAt)
  | succ m ih =>
    intro F _ _ _ Ψ hΨ
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨_, ih (fun z => (fderiv ℝ Ψ z).comp (ContinuousLinearMap.inl ℝ P E)) ?_, key Ψ hΨ⟩
    exact (hΨ.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
end GlobalTheory.TorsionForm.Hadamard
