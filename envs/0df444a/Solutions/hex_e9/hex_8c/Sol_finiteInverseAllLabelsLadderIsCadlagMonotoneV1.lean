-- Prove2me | solution 1 for finiteInverseAllLabelsLadderIsCadlagMonotoneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:28:06.235344+00:00
-- url     : https://prove2.me/submissions/79e6f1ef-96d3-4e04-a1a8-4158d082d706

import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- The previously known bounded-horizon ladder path theorem suffices
to obtain global monotonicity and càdlàg paths when every inverse
label is finite. This avoids a second direct inverse continuity proof. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hfin : ∀ᵐ w ∂P, ∀ s : NNReal, inverseLocalTime L s w ≠ ⊤) :
    let Y (s : NNReal) (w : Ω) := ((inverseLocalTime L s w).untopD 0,
      (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
    ∀ᵐ w ∂P, Monotone (fun s => (Y s w).1) ∧ Monotone (fun s => (Y s w).2) ∧
      ∀ t : NNReal, ContinuousWithinAt (fun s => Y s w) (Ici t) t ∧
        (t = 0 ∨ ∃ y : NNReal × NNReal, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 y)) := by
  dsimp only
  filter_upwards [hfin,hX.2.2.2.2] with w hw hpath
  let Y (s : NNReal) := ((inverseLocalTime L s w).untopD 0,
    (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
  have hCut (H : NNReal) :
      Monotone (fun s => (Y (min s H)).1) ∧ Monotone (fun s => (Y (min s H)).2) ∧
      ∀ t : NNReal, ContinuousWithinAt (fun s => Y (min s H)) (Ici t) t := by
    obtain ⟨h1,h2,h3⟩ := Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag X L w H (hw H) hpath
    exact ⟨h1,h2,fun t => (h3 t).1⟩
  have hMon1 : Monotone (fun s => (Y s).1) := by
    intro s t hst
    have h := (hCut t).1 hst
    simpa only [min_eq_left hst,min_self] using h
  have hMon2 : Monotone (fun s => (Y s).2) := by
    intro s t hst
    have h := (hCut t).2.1 hst
    simpa only [min_eq_left hst,min_self] using h
  refine ⟨hMon1,hMon2,fun t => ⟨?_,?_⟩⟩
  · let H := t+1
    have htH : t < H := lt_add_of_pos_right _ zero_lt_one
    have hN : (fun u => Y (min u H)) =ᶠ[𝓝[Ici t] t] Y := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htH)] with u hu
      rw [min_eq_left (show u < H from hu).le]
    have h := ((hCut H).2.2 t).tendsto.congr' hN
    change Tendsto Y (𝓝[Ici t] t) (𝓝 (Y t))
    simpa only [min_eq_left htH.le] using h
  · exact Or.inr ⟨(Function.leftLim (fun s => (Y s).1) t,
      Function.leftLim (fun s => (Y s).2) t),
      (hMon1.tendsto_leftLim t).prodMk_nhds (hMon2.tendsto_leftLim t)⟩
