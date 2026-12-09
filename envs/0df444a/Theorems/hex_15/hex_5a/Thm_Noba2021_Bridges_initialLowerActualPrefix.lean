-- Prove2me | Theorems.hex_15.hex_5a.Thm_Noba2021_Bridges_initialLowerActualPrefix
-- name    : Noba2021.Bridges.initialLowerActualPrefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:58:34.052708+00:00
-- url     : https://prove2.me/theorems/155a4a37-171a-5b71-b5b1-9f909a4eeb33
-- title:
--   Actual lower-first regulator episode including initial injection
-- statement:
--   The initial lower-reflected process determines the first upper encounter. Before that encounter the chosen two-sided path pays no dividends and only its explicit lower regulator acts.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_fd.hex_1d.Thm_Noba2021_Bridges_initialLowerReflectedRunningRegulator
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_8e.hex_57.Thm_Noba2021_Bridges_oneSidedReflectionPrefix
import Theorems.hex_19.hex_41.Thm_Noba2021_Bridges_strictCrossingAnchorFacts
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.initialLowerActualPrefix (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (x a : ℝ) (ha : 0 < a) (L R : StieltjesFunction ℝ) :
    let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
    let S := LevyExtrema.SBA.runSup (fun u => -p u)
    let f (t : ℝ≥0) := max x (S t)+p t
    let U := firstAbove (fun t (_ : Unit) => f t) a ()
    PathHyp Y a →
    (∀ t<0, L t=0) → (∀ t<0, R t=0) →
    (∀ t, Y t-L t+R t ∈ Icc 0 a) →
    L.measure {t | Y t-L t+R t<a}=0 →
    R.measure {t | 0<Y t-L t+R t}=0 →
    ∀ t : ℝ, (t.toNNReal:WithTop ℝ≥0) < U →
      L t=0 ∧ R t=if t<0 then 0 else max 0 (S t.toNNReal-x) := by sorry
