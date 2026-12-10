-- Prove2me | solution 1 for Mata2024.Bridges.shiftedFirstPassagesMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:00:02.880065+00:00
-- url     : https://prove2.me/submissions/6788a3ad-dc03-440d-839b-11d74ccdc3f9

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (b x : ℝ) :
    let U : Ω→ℝ≥0∞ := firstAbove (fun t w => x+M.X t w) b
    let D : Ω→ℝ≥0∞ := firstBelow (fun t w => x+M.X t w) 0
    Measurable U ∧ Measurable D := by
  dsimp only
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let A (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  let B (t : ℝ≥0) (ω : Ω) := -(A t ω)
  have hc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t :=
    M.levy.cadlag_ae.mono (fun ω h t => continuousWithinAt_const.add (h t).1)
  have hU := Noba2021.Bridges.adaptedStrictPassageStopping N A b
    (fun t => measurable_const.add (M.adapted t)) hc
  have hD := Noba2021.Bridges.adaptedStrictPassageStopping N B 0
    (fun t => (measurable_const.add (M.adapted t)).neg) (hc.mono (fun ω h t => (h t).neg))
  have he : firstBelow A 0 = Noba2021.firstAbove B 0 := by
    funext ω
    unfold firstBelow Noba2021.firstAbove
    congr 1
    ext z
    constructor
    · rintro ⟨t,ht,hy,rfl⟩; exact ⟨t,ht,neg_pos.mpr hy,rfl⟩
    · rintro ⟨t,ht,hy,rfl⟩; exact ⟨t,ht,neg_pos.mp hy,rfl⟩
  refine ⟨hU.measurable.mono hU.measurableSpace_le le_rfl,?_⟩
  change Measurable (fun ω => (firstBelow A 0 ω:ℝ≥0∞))
  rw [he]
  exact hD.measurable.mono hD.measurableSpace_le le_rfl
