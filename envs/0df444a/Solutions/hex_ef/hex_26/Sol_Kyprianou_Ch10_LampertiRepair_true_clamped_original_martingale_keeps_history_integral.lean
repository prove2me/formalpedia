-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.true_clamped_original_martingale_keeps_history_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:17:24.056965+00:00
-- url     : https://prove2.me/submissions/d5023a6a-6209-4d4d-ab4e-a16d52864ba2

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_9f.hex_15.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_adapted_clamped_evaluation_version
import Theorems.hex_c8.hex_f8.Thm_Kyprianou_Ch10_LampertiRepair_bounded_martingale_optional_sampling_on_actual_stopped_history

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (M : Time → Ω → ℝ)
    (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (B : Time → ℝ) (hDom : ∀ a : Time, ∀ᵐ w ∂P, ∀ t ≤ a, ‖M t w‖ ≤ B a)
    (θ : Ω → Mass) (hθ : IsStoppingTime F θ)
    : ∃ W : Time → Ω → ℝ, StronglyAdapted F W ∧
      (∀ a, Integrable (W a) P) ∧
      (∀ᵐ w ∂P, ∀ a : Time, W a w = M (min (a : Mass) (θ w)).toNNReal w) ∧
      ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[F a] A →
        (∫ w in A, W a w ∂P) = ∫ w in A, W b w ∂P := by
  obtain ⟨W,hW,hWEq⟩ := Kyprianou.Ch10.LampertiRepair.right_continuous_adapted_clamped_evaluation_version P F M hM.stronglyAdapted hR θ hθ
  let σ (a : Time) (w : Ω) : Time := (min (a : Mass) (θ w)).toNNReal
  have hFin (a : Time) (w : Ω) : min (a : Mass) (θ w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have hc (a : Time) (w : Ω) : (σ a w : Mass) = min (a : Mass) (θ w) :=
    ENNReal.coe_toNNReal (hFin a w)
  have hCap (a : Time) (w : Ω) : σ a w ≤ a := by
    exact ENNReal.coe_le_coe.mp (by rw [hc]; exact min_le_left _ _)
  have hMon (a b : Time) (hab : a ≤ b) (w : Ω) : σ a w ≤ σ b w :=
    ENNReal.coe_le_coe.mp (by rw [hc,hc]; exact min_le_min_right _ (ENNReal.coe_le_coe.mpr hab))
  have hStop (a : Time) : IsStoppingTime F (fun w => (σ a w : WithTop Time)) := by
    intro t
    have H : {w | (σ a w : WithTop Time) ≤ t} = {w | (a : Mass) ≤ (t : Mass)} ∪
        {w | θ w ≤ (t : Mass)} := by
      ext w
      simp only [mem_setOf_eq,mem_union,WithTop.coe_le_coe]
      rw [← ENNReal.coe_le_coe,hc,min_le_iff]
    rw [H]
    exact (MeasurableSet.const _).union (hθ t)
  have hI (a : Time) : Integrable (W a) P := by
    apply Integrable.of_bound ((hW a).mono (F.le _) |>.aestronglyMeasurable) (B a)
    filter_upwards [hWEq,hDom a] with w hw h
    rw [hw a]
    exact h _ (hCap a w)
  let Y (a : Time) (w : Ω) := M (σ a w) w
  have hEq (a : Time) : W a =ᵐ[P] Y a := hWEq.mono (fun _ hw => hw a)
  have hYI (a : Time) : Integrable (Y a) P := (hI a).congr (hEq a)
  refine ⟨W,hW,hI,hWEq,?_⟩
  intro a b hab A hAF
  let A₁ := A ∩ {w | (a : Mass) < θ w}
  let A₂ := A ∩ {w | θ w ≤ (a : Mass)}
  have hAm₁ : MeasurableSet[F a] A₁ := hAF.inter (hθ.measurableSet_gt a)
  have hAm₂ : MeasurableSet[F a] A₂ := hAF.inter (hθ a)
  have hAU : A₁ ∪ A₂ = A := by
    ext w
    change (w ∈ A ∧ (a : Mass) < θ w ∨ w ∈ A ∧ θ w ≤ (a : Mass)) ↔ w ∈ A
    by_cases H : (a : Mass) < θ w
    · simp [H]
    · simp [H,le_of_not_gt H]
  have hAd : Disjoint A₁ A₂ := by
    refine Set.disjoint_left.mpr (fun w h₁ h₂ => ?_)
    exact (show (a : Mass) < θ w from h₁.2).not_ge (show θ w ≤ (a : Mass) from h₂.2)
  have hHist : MeasurableSet[(hStop a).measurableSpace] A₁ := by
    apply ((hStop a).measurableSet A₁).mpr
    refine ⟨(le_iSup (fun s : Time => F s) a) _ hAm₁,?_⟩
    intro t
    by_cases h : a ≤ t
    · exact (F.mono h _ hAm₁).inter (hStop a t)
    · have hEmpty : A₁ ∩ {w | (σ a w : WithTop Time) ≤ t} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        have hSa : σ a w = a := by
          change (min (a : Mass) (θ w)).toNNReal = a
          rw [min_eq_left hw.1.2.le,ENNReal.toNNReal_coe]
        exact h (WithTop.coe_le_coe.mp (hSa ▸ hw.2))
      rw [hEmpty]
      exact (@MeasurableSet.empty Ω (F t))
  have hStopEq : (∫ w in A₁, Y a w ∂P) = ∫ w in A₁, Y b w ∂P :=
    Kyprianou.Ch10.LampertiRepair.bounded_martingale_optional_sampling_on_actual_stopped_history
      P F M hM hR (σ a) (σ b) (hStop a) (hStop b) (hMon a b hab)
      b (hCap b) (fun _ => B (b+1)) (integrable_const _) (hDom _) A₁ hHist
  have hPastStop : (∫ w in A₂, Y a w ∂P) = ∫ w in A₂, Y b w ∂P := by
    apply setIntegral_congr_fun (F.le _ _ hAm₂)
    intro w hw
    have ht : θ w ≤ (a : Mass) := hw.2
    have hC : σ a w = σ b w := by
      change (min (a:Mass) (θ w)).toNNReal = (min (b:Mass) (θ w)).toNNReal
      rw [min_eq_right ht,min_eq_right (ht.trans (ENNReal.coe_le_coe.mpr hab))]
    exact congrArg (fun t => M t w) hC
  change (∫ w in A, W a w ∂P) = ∫ w in A, W b w ∂P
  rw [integral_congr_ae (ae_restrict_of_ae (hEq a)),integral_congr_ae (ae_restrict_of_ae (hEq b)),← hAU]
  rw [setIntegral_union hAd (F.le _ _ hAm₂) (hYI a).integrableOn (hYI a).integrableOn,
      setIntegral_union hAd (F.le _ _ hAm₂) (hYI b).integrableOn (hYI b).integrableOn,
      hStopEq,hPastStop]
