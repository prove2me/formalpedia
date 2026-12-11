-- Prove2me | solution 1 for Mata2024.Bridges.upperAdaptedStoppedData
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:50:44.857636+00:00
-- url     : https://prove2.me/submissions/90596540-7502-4f54-99fb-0a14fa45e897

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_51.hex_fb.Thm_Mata2024_Bridges_adaptedRightContinuousProgressive
import Theorems.hex_32.hex_08.Thm_Mata2024_Bridges_rawStrictBelowIgnoresTimeZero
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_01.hex_03.Thm_Noba2021_Bridges_adaptedRunningSupFromCadlag
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_e7.hex_6f.Thm_Noba2021_Bridges_rawStrictPassageClockStopping
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x : ℝ) (hx : x∈Icc 0 b) (τ : Ω→WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    ∃ (Y : ℝ≥0→Ω→ℝ) (U : Ω→ℝ) (T : Ω→WithTop ℝ≥0),
      Adapted F Y ∧ Measurable[hτ.measurableSpace] U ∧ IsStoppingTime F T ∧
      ∀ᵐ ω ∂P, (∀ t,Y t ω=upper M b x t ω) ∧
        T ω=strictBelow (upper M b x) 0 ω ∧
        (∀ s : ℝ≥0,τ ω=(s:WithTop ℝ≥0) → U ω=upper M b x s ω) := by
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  letI : F.IsRightContinuous := M.rightContinuous
  obtain ⟨Z,hZa,hZ0,hZc,hZX⟩ := Noba2021.Bridges.adaptedCadlagModification N
  let S (t : ℝ≥0) (ω : Ω) := LevyExtrema.SBA.runSup (fun s => Z s ω) t
  let Y (t : ℝ≥0) (ω : Ω) := b-(max (b-x) (S t ω)-Z t ω)
  have hSa := Noba2021.Bridges.adaptedRunningSupFromCadlag F Z hZa hZc (congrFun hZ0)
  have hYa : Adapted F Y := fun t => measurable_const.sub ((measurable_const.max (hSa t)).sub (hZa t))
  have hYr (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun u => Y u ω) (Ici t) t :=
    continuousWithinAt_const.sub ((continuousWithinAt_const.max
      ((Noba2021.Bridges.runningSupForCadlag (fun t => Z t ω) (hZc ω) (congrFun hZ0 ω)).2.2 t)).sub (hZc ω t).1)
  have hp := Mata2024.Bridges.adaptedRightContinuousProgressive Y hYa hYr
  let U := stoppedValue Y τ
  obtain ⟨C,hC,hCs,hCE⟩ := Noba2021.Bridges.rawStrictPassageClockStopping 0
  let T (ω : Ω) := C (fun t => -Y t ω)
  have hT : IsStoppingTime F T := hCs F (fun t ω => -Y t ω) (fun t => (hYa t).neg)
  refine ⟨Y,U,T,hYa,measurable_stoppedValue hp hτ,hT,?_⟩
  filter_upwards [hZX] with ω ho
  have he (t : ℝ≥0) : Y t ω=upper M b x t ω := by
    have H : (fun t => Z t ω)=(fun t => M.X t ω) := funext ho
    simp only [Y,S,ho,H,upper,Kyprianou.Ch03.reflectedSup,N]
  have h0 : 0≤upper M b x 0 ω := by
    simp only [upper,Kyprianou.Ch03.reflectedSup,LevyExtrema.SBA.runSup,Icc_self,image_singleton,
      csSup_singleton,congrFun M.levy.start_zero ω,sub_zero,max_eq_left (sub_nonneg.mpr hx.2)]
    linarith [hx.1]
  have hh := Mata2024.Bridges.rawStrictBelowIgnoresTimeZero (upper M b x) ω 0 0
    (by simpa only [zero_add] using h0)
  refine ⟨he,?_,?_⟩
  · have H := hCE (fun t => -Y t ω) (fun t => (hYr ω t).neg)
    change T ω=_ at H
    rw [H]
    simp only [Noba2021.firstAbove,neg_pos,he]
    simpa only [zero_add,firstBelow] using hh.symm
  · intro s hs
    rw [show U ω=stoppedValue Y τ ω from rfl,stoppedValue,hs]
    exact he s
