-- Prove2me | Theorems.hex_01.hex_a2.Thm_Noba2021_Bridges_initialUpperContact
-- name    : Noba2021.Bridges.initialUpperContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:07:18.974045+00:00
-- url     : https://prove2.me/theorems/01a2bf3b-808a-537a-9e1d-44424789d763
-- title:
--   Exact first upper contact after the initial lower-reflected episode
-- statement:
--   Include time-zero overshoots, and at a positive first upper encounter use the unchanged left limit of the running shortfall. No injection atom occurs at the upper contact.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_15.hex_5a.Thm_Noba2021_Bridges_initialLowerActualPrefix
import Theorems.hex_8d.hex_8b.Thm_Noba2021_Bridges_runningSupUnchangedAtDrawdown
import Theorems.hex_6c.hex_c6.Thm_Noba2021_Bridges_stieltjesPostJumpClip
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.initialUpperContact (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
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
    ∀ t : ℝ≥0, U = (t:WithTop ℝ≥0) →
      Y t-L t+R t=a ∧ R t=leftLim R (t:ℝ) := by sorry
