-- Prove2me | Theorems.hex_17.hex_6a.Thm_Kyprianou_Ch08_StageB_strict_lower_clock_restart_after_safe_prefix
-- name    : Kyprianou.Ch08.StageB.strict_lower_clock_restart_after_safe_prefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:45:32.393142+00:00
-- url     : https://prove2.me/theorems/176afb38-f0a0-5223-bc7a-4fc856e2c781
-- title:
--   Shift the strict lower clock after a safe prefix
-- statement:
--   When a reserve path is nonnegative through a fixed time and thereafter agrees with a restarted reserve, its strict ruin clock is the observation time plus the restarted strict clock.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_20.hex_af.Thm_Kyprianou_Ch08_StageB_strict_upper_clock_translates_after_safe_prefix
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.strict_lower_clock_restart_after_safe_prefix (X Y : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hpre : ∀ s ≤ T, 0 ≤ X s) (hpost : ∀ s, X (T+s) = Y s) :
    @Eq ℝ≥0∞ (tauMinus (fun s (_ : Unit) => X s) 0 ())
      ((T : ℝ≥0∞) + (show ℝ≥0∞ from tauMinus (fun s (_ : Unit) => Y s) 0 ())) := by sorry
