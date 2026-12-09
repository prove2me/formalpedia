-- Prove2me | Theorems.hex_44.hex_0d.Thm_Noba2021_Bridges_drawdownSilenceLeg
-- name    : Noba2021.Bridges.drawdownSilenceLeg
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:45:10.228397+00:00
-- url     : https://prove2.me/theorems/440d003b-11d1-5e9a-b245-bb689672e21c
-- title:
--   No lower regulation before the next opposite drawdown
-- statement:
--   With the driver restarted from the cap, the one-sided upper-reflected path stays nonnegative up to every strictly earlier horizon than the drawdown clock. Sign reversal gives the lower-reflected counterpart.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_91.hex_2d.Thm_Noba2021_Bridges_shiftedRealRunningSup
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_19.hex_41.Thm_Noba2021_Bridges_strictCrossingAnchorFacts
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.drawdownSilenceLeg (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (a s T : ℝ) (ha : 0 < a) :
    let τ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    let y (t : ℝ) := a+p (t-s).toNNReal
    ((T-s).toNNReal:WithTop ℝ≥0) < τ →
      ∀ t ≤ T, 0 ≤ y t - max 0 (rsup (fun z => y z-a) t) := by sorry
