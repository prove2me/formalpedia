-- Prove2me | Theorems.hex_20.hex_af.Thm_Kyprianou_Ch08_StageB_strict_upper_clock_translates_after_safe_prefix
-- name    : Kyprianou.Ch08.StageB.strict_upper_clock_translates_after_safe_prefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:23:17.764192+00:00
-- url     : https://prove2.me/theorems/20af7f1b-737e-5831-ba9c-a6f0ec073c8b
-- title:
--   Translate a strict upper crossing after its safe prefix
-- statement:
--   If a path is at or below the upper level through an observation time, its strict upper passage clock is the observation time plus the strict upper clock for its shifted future, including infinite clocks.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Kyprianou.Ch08
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.strict_upper_clock_translates_after_safe_prefix {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (t : ℝ≥0) (c : ℝ) (hpre : ∀ s ≤ t, X s w ≤ c) :
    @Eq ℝ≥0∞ (tauPlus X c w)
      ((t : ℝ≥0∞) + (show ℝ≥0∞ from tauPlus (fun s (_ : Unit) => X (t + s) w) c ())) := by sorry
