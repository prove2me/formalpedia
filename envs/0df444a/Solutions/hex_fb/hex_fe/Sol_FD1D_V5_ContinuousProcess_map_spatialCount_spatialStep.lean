-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.map_spatialCount_spatialStep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:19:07.805891+00:00
-- url     : https://prove2.me/submissions/28375470-e92f-4806-a7d3-0588fd95c5c6

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_04.hex_39.Thm_FD1D_V5_ContinuousProcess_leafPairLaw_map_move
import Theorems.hex_6a.hex_11.Thm_FD1D_V5_ContinuousProcess_noise_demand_ne_zero_ae
import Theorems.hex_4a.hex_73.Thm_FD1D_V5_ContinuousProcess_map_noiseLeaves_eq_leafPairLaw
import Theorems.hex_2c.hex_08.Thm_FD1D_FiniteLaw_toMeasure_map
import Theorems.hex_e4.hex_1a.Thm_FD1D_V5_spatialCount_measurable
import Theorems.hex_1f.hex_a5.Thm_FD1D_V5_spatialCount_spatialStep_eq_selectedIndex
import Theorems.hex_7e.hex_0d.Thm_FD1D_V5_spatialStep_noise_measurable
attribute [local simp] FD1D.FiniteLaw.toMeasure_map



set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (s : SpatialState m) :
    Measure.map (spatialCount L)
        (Measure.map (spatialStep L a fallback s) noiseLaw) =
      (Dynamics.kernel
        (L := L) (m := m) a ha hm).toKernel (spatialCount L s) := by
  rw [Measure.map_map (spatialCount_measurable L)
    (spatialStep_noise_measurable L a fallback s)]
  let pairMap : Noise → DyadicNode L × DyadicNode L := fun z =>
    ((Dynamics.stateDyadicMass a (spatialCount L s)).selectedIndex
        (z.1 : ℝ),
      DyadicMass.uniformArrivalLeaf L (z.2 : ℝ))
  let moveMap : DyadicNode L × DyadicNode L →
      InventoryState (DyadicNode L) m := fun p =>
    InventoryState.move (spatialCount L s) p.1 p.2
  have hpair :
      Measurable pairMap := by
    exact
      (((Dynamics.stateDyadicMass
        a (spatialCount L s)).selectedIndex_measurable.comp
          (measurable_subtype_coe.comp measurable_fst)).prodMk
        ((DyadicMass.uniformArrivalMass L).selectedIndex_measurable.comp
          (measurable_subtype_coe.comp measurable_snd)))
  have hmove : Measurable moveMap :=
    measurable_of_finite _
  have hpath :
      (spatialCount L ∘ spatialStep L a fallback s) =ᵐ[noiseLaw]
        moveMap ∘ pairMap := by
    filter_upwards [noise_demand_ne_zero_ae] with z hz
    exact spatialCount_spatialStep_eq_selectedIndex
      L a ha hm fallback s z hz
  rw [Measure.map_congr hpath]
  rw [← Measure.map_map hmove hpair]
  rw [show Measure.map pairMap noiseLaw =
      (leafPairLaw (L := L) a ha hm s).toMeasure by
    exact map_noiseLeaves_eq_leafPairLaw a ha hm s]
  rw [FiniteLaw.toMeasure_map
    (leafPairLaw (L := L) a ha hm s) moveMap hmove]
  rw [leafPairLaw_map_move a ha hm s]
  rfl
end FD1D.V5.ContinuousProcess
