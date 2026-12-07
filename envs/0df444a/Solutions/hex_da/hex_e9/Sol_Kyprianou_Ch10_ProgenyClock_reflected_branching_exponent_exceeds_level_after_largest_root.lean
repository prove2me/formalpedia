-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.reflected_branching_exponent_exceeds_level_after_largest_root
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:19:38.069264+00:00
-- url     : https://prove2.me/submissions/e72b1c49-8885-423f-a926-20b5f9757d62

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
set_option autoImplicit false

theorem solution
    (T : Mechanism.Parameters) (ψ : ℝ → ℝ) (q : Time)
    (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T θ.toNNReal)
    (hg : MechanismGrows T)
    (hRoot : PhiIsLargestRoot ψ (q : ℝ)) :
    ∀ θ : ℝ, Phi ψ (q : ℝ) < θ → (q : ℝ) < ψ θ := by
  intro θ hθ
  by_contra! hBad
  have hθ0 : 0 ≤ θ := hRoot.2.1.1.trans hθ.le
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hg.eventually (eventually_gt_atTop (q : ℝ)))
  let d : Time := max θ.toNNReal b
  have hθd : θ ≤ (d : ℝ) := by
    have hh : θ.toNNReal ≤ d := le_max_left _ _
    simpa [Real.coe_toNNReal _ hθ0] using NNReal.coe_le_coe.mpr hh
  have hd : (q : ℝ) < ψ (d : ℝ) := by
    rw [hψ _ d.coe_nonneg,Real.toNNReal_coe]
    exact hb d (le_max_right _ _)
  have hc : ContinuousOn ψ (Icc θ (d : ℝ)) := by
    refine ((Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.1.comp
      continuous_real_toNNReal).continuousOn.congr ?_
    intro z hz
    exact hψ z (hθ0.trans hz.1)
  obtain ⟨r,hr,hq⟩ := intermediate_value_Icc hθd hc ⟨hBad,hd.le⟩
  have hrle : r ≤ Phi ψ (q : ℝ) := hRoot.2.2 _ ⟨hθ0.trans hr.1,hq⟩
  exact hθ.not_ge (hr.1.trans hrle)

