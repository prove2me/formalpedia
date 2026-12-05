-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.stoppedObservableAndFuturePathProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:20:02.438976+00:00
-- url     : https://prove2.me/submissions/eedf9719-9da2-4e8e-abee-6da8c97e07b1

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch03
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- On finite stopping, an arbitrary stopped measurable observable
    and the full actual future increment path have product law. -/
theorem solution {Ω E : Type} [m : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hNat : IsCompletedNaturalFiltration P X F)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (H : Ω → E) (hHm : Measurable H)
    (hH : ∀ A : Set E, MeasurableSet A → ∀ s : ℝ≥0,
      MeasurableSet[F s] (H ⁻¹' A ∩ {w | τ w ≤ (s : WithTop ℝ≥0)})) :
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let μ := P.restrict {w | τ w ≠ ⊤}
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w + t) w - X (r w) w
    μ.map (fun w => (H w,Y w)) =
      (μ.map H).prod (P.map (fun w t => X t w)) := by
  classical
  intro r μ Y
  let Z : Ω → (ℝ≥0 → ℝ) := fun w t => X t w
  have hY (t : ℝ≥0) : Measurable (Y · t) := by
    have hr := (hτ.measurable').untopD (0 : ℝ≥0)
    exact (hJoint.comp ((hr.add_const t).prodMk measurable_id)).sub
      (hJoint.comp (hr.prodMk measurable_id))
  have hYm : Measurable Y := measurable_pi_lambda _ hY
  have hZm : Measurable Z := measurable_pi_lambda _ fun t =>
    hJoint.comp (measurable_const.prodMk measurable_id)
  have hFin (w : Ω) (hw : τ w ≠ ⊤) : τ w = (r w : WithTop ℝ≥0) := by
    obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hw
    change τ w = (((τ w).untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0)
    rw [← hs,WithTop.untopD_coe]
  haveI : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure (P.restrict {w | τ w ≠ ⊤}))
  haveI := Measure.isFiniteMeasure_map μ (fun w => (H w,Y w))
  change μ.map (fun w => (H w,Y w)) = (μ.map H).prod (P.map Z)
  apply Measure.ext_prod
  intro A B hA hB
  let C := H ⁻¹' A
  let I : Ω → ℝ := C.indicator (fun _ => 1)
  have hIm : Measurable I := measurable_const.indicator (hA.preimage hHm)
  have hp := strongMarkovAtExtendedStoppingTime P F X hX hNat τ hτ r
    (fun w hw => hFin w (bne_iff_ne.mp hw)) C (hH A hA)
  simp only [bne_iff_ne] at hp
  change μ.map (fun w => (I w,Y w)) = (μ.map I).prod (P.map Z) at hp
  have he := congrArg (fun (m : Measure (ℝ × (ℝ≥0 → ℝ))) => m ({1} ×ˢ B)) hp
  have hOne : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  have hIS : I ⁻¹' ({1} : Set ℝ) = C := by
    ext w
    by_cases hw : w ∈ C <;> simp [I, hw]
  rw [Measure.map_apply (hIm.prodMk hYm) (hOne.prod hB), Measure.prod_prod,
    Measure.map_apply hIm hOne, hIS] at he
  rw [Measure.map_apply (hHm.prodMk hYm) (hA.prod hB), Measure.prod_prod,
    Measure.map_apply hHm hA]
  convert he using 2
  ext w
  change (H w ∈ A ∧ Y w ∈ B) ↔ (I w ∈ ({1} : Set ℝ) ∧ Y w ∈ B)
  exact and_congr (show w ∈ I ⁻¹' ({1} : Set ℝ) ↔ w ∈ C by rw [hIS]).symm Iff.rfl
