-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.nonnegative_right_continuous_martingale_in_right_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:53:43.38218+00:00
-- url     : https://prove2.me/submissions/b0b0d6a9-88e9-4102-b794-3d9429d72f41

import Theorems.hex_ed.hex_29.Thm_Kyprianou_Ch10_LampertiRepair_nonnegative_equal_mass_gives_set_integral_convergence
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M F P)
    (hNon : ∀ t w, 0 ≤ M t w)
    (hR : ∀ w t, ContinuousWithinAt (fun s => M s w) (Ici t) t) :
    Martingale M F.rightCont P := by
  have ha (t : ℝ≥0) : StronglyMeasurable[F.rightCont t] (M t) :=
    (hM.stronglyMeasurable t).mono ((F.le_rightCont) t)
  refine ⟨ha,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.rightCont.le s) (hM.integrable t)
    (fun _ _ _ => (hM.integrable s).integrableOn) (fun A hA _ => ?_)
    (ha s).aestronglyMeasurable).symm
  rcases eq_or_lt_of_le hst with rfl|hs
  · rfl
  have hh : ∃ᶠ r : ℝ≥0 in 𝓝[>] s, r ∈ Ioo s t :=
    Eventually.frequently ((eventually_nhdsWithin_of_forall fun _ h => h).and
      (nhdsWithin_le_nhds (gt_mem_nhds hs)))
  obtain ⟨g,hg,hgst⟩ := exists_seq_forall_of_frequently hh
  have hMs (n : ℕ) : (∫ w, M (g n) w ∂P) = ∫ w, M s w ∂P := by
    simpa only [setIntegral_univ] using
      (hM.setIntegral_eq (hgst n).1.le (MeasurableSet.univ : MeasurableSet[F s] (univ : Set Ω))).symm
  have hAt (n : ℕ) : MeasurableSet[F (g n)] A := by
    have H : F.rightCont s ≤ F (g n) := by
      rw [F.rightCont_eq]
      exact iInf₂_le (g n) (hgst n).1
    exact H _ hA
  have hSet (n : ℕ) : (∫ w in A, M (g n) w ∂P) = ∫ w in A, M t w ∂P :=
    hM.setIntegral_eq (hgst n).2.le (hAt n)
  have hLim : ∀ᵐ w ∂P, Tendsto (fun n => M (g n) w) atTop (𝓝 (M s w)) := by
    exact Eventually.of_forall fun w =>
      (show Tendsto (fun r => M r w) (𝓝[≥] s) (𝓝 (M s w)) from hR w s).comp
        (hg.mono_right (nhdsWithin_mono _ Ioi_subset_Ici_self))
  have H := Kyprianou.Ch10.LampertiRepair.nonnegative_equal_mass_gives_set_integral_convergence P (fun n => M (g n)) (M s)
    (fun n => hM.integrable (g n)) (hM.integrable s) (fun n => hNon (g n)) (hNon s) hLim hMs A
  exact tendsto_nhds_unique H (by simpa only [hSet] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ w in A, M t w ∂P) atTop (𝓝 (∫ w in A, M t w ∂P))))
