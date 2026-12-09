-- Prove2me | solution 1 for Noba2021.Bridges.realLevyLawAdapter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:30:32.570411+00:00
-- url     : https://prove2.me/submissions/0bff8e5d-ffa6-4869-b685-1e67c9c4b6d5

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    Kyprianou.Ch06.IsRealLevyProcess P M.X := by
  refine ⟨fun t => (M.adapted t).mono (F.le t) le_rfl, ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall (fun ω => congrFun M.levy.start_zero ω)
  · intro s t
    have hs := (M.levy.stationary_increments s t).map_eq
    change P.map (fun ω => M.X (s+t) ω - M.X s ω) =
      P.map (fun ω => M.X t ω - M.X 0 ω) at hs
    rw [M.levy.start_zero] at hs
    simpa only [sub_zero] using hs
  · intro n times h A hA
    have hi := M.levy.indep_increments n times h.monotone
    have hp := hi.measure_inter_preimage_eq_mul Finset.univ (sets := A) (fun i _ => hA i)
    have hs :
        (⋂ i ∈ (Finset.univ : Finset (Fin n)),
          increment M.X (times i.castSucc) (times i.succ) ⁻¹' A i) =
        {ω | ∀ i : Fin n, M.X (times i.succ) ω - M.X (times i.castSucc) ω ∈ A i} := by
      ext ω
      simp [increment]
    rw [hs] at hp
    exact hp
  · filter_upwards [M.levy.cadlag_ae] with ω hω
    exact fun t => ⟨(hω t).1,Or.inr (hω t).2⟩
