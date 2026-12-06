-- Prove2me | solution 1 for Kyprianou.Ch09.boundedAEStoppedEvaluationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:29:36.542508+00:00
-- url     : https://prove2.me/submissions/d5534fd2-37d5-4acc-884e-7c04161caec2

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_68.hex_cd.Thm_AvramDividend_Classical_bounded_stopping_dyadic_grid_approximation

open MeasureTheory Filter Set Topology
open scoped NNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, AEMeasurable (X t) P)
    (hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (T : ℝ≥0)
    (hT : ∀ w, τ w ≤ T) : AEMeasurable (fun w => X (τ w) w) P := by
  classical
  obtain ⟨u,S,hmem,hcell,hlo,hconv⟩ :=
    AvramDividend.Classical.bounded_stopping_dyadic_grid_approximation F τ hτ T hT
  have hU (n : ℕ) : AEMeasurable (fun w => X (u n w) w) P := by
    let g := fun s : ℝ≥0 => {w : Ω | u n w = s}.indicator (X s)
    have hgm (s : ℝ≥0) (hs : s ∈ S n) : AEMeasurable (g s) P :=
      (hm s).indicator (F.le s _ (hcell n s hs))
    have he : (fun w => X (u n w) w) = fun w => ∑ s ∈ S n, g s w := by
      funext w
      rw [Finset.sum_eq_single (u n w)]
      · exact (indicator_of_mem (show w ∈ {v | u n v = u n w} from rfl) _).symm
      · intro s _ hs
        exact indicator_of_notMem (show w ∉ {v | u n v = s} from Ne.symm hs) _
      · exact fun h => (h (hmem n w)).elim
    rw [he]
    have hsum (b : Finset ℝ≥0) (hbs : b ⊆ S n) :
        AEMeasurable (fun w => ∑ s ∈ b, g s w) P := by
      induction b using Finset.induction_on with
      | empty => simpa using (aemeasurable_const : AEMeasurable (fun _ : Ω => (0 : ℝ)) P)
      | insert a b hab ih =>
          simp only [Finset.sum_insert hab]
          exact (hgm a (hbs (Finset.mem_insert_self _ _))).add
            (ih ((Finset.subset_insert _ _).trans hbs))
    exact hsum _ (Finset.Subset.refl _)
  apply aemeasurable_of_tendsto_metrizable_ae atTop hU
  filter_upwards [hr] with w hw
  have hc : Tendsto (fun n => u n w) atTop (𝓝[Ici (τ w)] (τ w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hconv w,Eventually.of_forall (hlo w)⟩
  exact (hw (τ w)).tendsto.comp hc
