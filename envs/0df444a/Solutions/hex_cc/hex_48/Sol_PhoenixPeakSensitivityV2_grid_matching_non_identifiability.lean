-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.grid_matching_non_identifiability
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:48:37.890695+00:00
-- url     : https://prove2.me/submissions/1cca428e-f6cb-487c-b7ab-9f5bb99148ff

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution {α : Type}
    (gridErr : (Nat → Int) → (Int → Nat → Int) → α)
    (peakStart : Int → Int) (W : Nat) (d2 : Int) (w : TrialWorld)
    (hdiff : coincidentWindowSumInt w.trace W (peakStart d2) w.clockOffset ≠
             trueCoincidentDraw peakStart W w) :
    ∃ w' : TrialWorld,
      w'.physDate = d2 ∧
      exportedTelemetry w' = exportedTelemetry w ∧
      gridErr w'.gridAuthor w'.gridEIA = gridErr w.gridAuthor w.gridEIA ∧
      trueCoincidentDraw peakStart W w' ≠ trueCoincidentDraw peakStart W w := by
  refine ⟨⟨w.trace, w.exportDateCSV, w.exportDateXLSX, w.gridAuthor, w.gridEIA, d2, w.clockOffset⟩,
          rfl, rfl, rfl, ?_⟩
  simpa [trueCoincidentDraw] using hdiff
