-- Prove2me | solution 1 for Mata2024.lemma2_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:40:52.477677+00:00
-- url     : https://prove2.me/submissions/c51ce1c5-d616-45b5-acbd-257556317e2a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ad.hex_9b.Thm_Mata2024_Bridges_drawdownCandidateContinuousFromOccupation
import Theorems.hex_70.hex_72.Thm_Mata2024_Bridges_adaptedDrawdownOccupationData
import Theorems.hex_c2.hex_b3.Thm_Mata2024_Bridges_drawdownOccupationNullOfLowerRegular
import Theorems.hex_f7.hex_1e.Thm_Mata2024_Bridges_drawdownContinuousLowerRegular
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ→ℝ) (hw : Payoff w (q+r) r β) :
    (∀ b ≥ 0, ContinuousWithinAt (g M (q+r) r β w) (Ici b) b) ∧
      (downRegular M → ContinuousOn (g M (q+r) r β w) (Ici 0)) := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  obtain ⟨D,haD,hcD,hmD,hmT,_,hD⟩ := Mata2024.Bridges.adaptedDrawdownOccupationData M
  have he : ∀ᵐ ω ∂P, ∀ t,D t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω := by
    filter_upwards [hD] with ω ho
    intro t
    have H := (ho 0 le_rfl).1 t
    simpa [upper] using H.symm
  have hE : ∀ᵐ ω ∂P, ∀ t,
      D t ω = LevyExtrema.SBA.runSup (fun u => N.X u ω) t-N.X t ω := by
    filter_upwards [he,M.levy.cadlag_ae] with ω he hc
    intro t
    have H := Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω) hc (congrFun M.levy.start_zero ω)
    rw [he t,Kyprianou.Ch03.reflectedSup,max_eq_right ((H.2.1 t).2)]
  have hOcc (h : downRegular M) :=
    Mata2024.Bridges.drawdownOccupationNullOfLowerRegular N h D haD hmD hE
  have hCont (h : downRegular M) (b : ℝ) :
      ∀ᵐ ω ∂P, ContinuousAt (fun a => (Noba2021.firstAbove D a ω : ℝ≥0∞)) b :=
    Mata2024.Bridges.drawdownContinuousLowerRegular N h D haD (ae_of_all _ hcD) he b
  exact Mata2024.Bridges.drawdownCandidateContinuousFromOccupation P F M q r β hq hr hβ w hw
    D hmD hmT hD hOcc hCont
