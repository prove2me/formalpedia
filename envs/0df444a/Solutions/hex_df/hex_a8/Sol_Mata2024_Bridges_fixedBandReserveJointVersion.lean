-- Prove2me | solution 1 for Mata2024.Bridges.fixedBandReserveJointVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:51.436885+00:00
-- url     : https://prove2.me/submissions/0c88b45b-e703-4011-91ed-2cade1257630

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x : ℝ) (hb : Eligible M b) :
    ∃ Z : Ω×ℝ→ℝ, Measurable Z ∧ (∀ z,0≤Z z) ∧
      ∀ᵐ ω ∂P, ∀ t,Z (ω,t)=reserve M x (barrier M b x) t.toNNReal ω := by
  let π := barrier M b x
  have H := (Noba2021.reflection_exists P F M b x hb).1
  have hm (t : ℝ≥0) : Measurable (reserve M x π t) :=
    ((measurable_const.add ((M.adapted t).mono (F.le t) le_rfl)).sub
      ((H.1.1 t).mono (F.le t) le_rfl)).add ((H.1.2.1 t).mono (F.le t) le_rfl)
  have hc : ∀ᵐ ω ∂P, ∀ t,ContinuousWithinAt (fun s => reserve M x π s ω) (Ici t) t := by
    filter_upwards [M.levy.cadlag_ae,H.1.2.2] with ω ho hp
    intro t
    exact ((continuousWithinAt_const.add (ho t).1).sub (hp.2.2.2.2.1 t)).add (hp.2.2.2.2.2 t)
  obtain ⟨Z,hmZ,hZ⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P (reserve M x π) hm hc
  refine ⟨fun z => max 0 (Z z),measurable_const.max hmZ,fun z => le_max_left _ _,?_⟩
  filter_upwards [hZ,H.2] with ω hz hB
  intro t
  rw [hz t,max_eq_right (hB.1 t.toNNReal).1]
