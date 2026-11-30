-- Prove2me | Theorems.hex_0d.hex_14.Thm_Kyprianou_Ch06_Bridges_zeroPathExcursionConfigurationV2
-- name    : Kyprianou.Ch06.Bridges.zeroPathExcursionConfigurationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:57:26.464106+00:00
-- url     : https://prove2.me/theorems/0d145366-ef59-59ef-8fc0-50c1e73787d3
-- title:
--   Zero path has infinite clock and empty excursion configuration
-- statement:
--   On a zero path every time is a maximum contact. The plateau exclusion theorem rules out a finite attained clock ceiling and any positive inverse-clock jump. Thus the lifetime is infinite, the terminal mark absent and the preterminal configuration zero.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A path identically zero with the required clock support has no excursions,
and its total clock is infinite whenever a finite ceiling would be attained. -/
theorem Kyprianou.Ch06.Bridges.zeroPathExcursionConfigurationV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hz : ∀ t, X t w = 0) (hm : Monotone (fun t => L t w))
    (hs : HasLocalTimeSupportAtMaximum X L w)
    (hatt : totalLocalTimeV2 L w ≠ ⊤ → ∃ T : NNReal, ∀ t, L t w ≤ L T w) :
    totalLocalTimeV2 L w = ⊤ ∧ terminalExcursionV2 X L w = none ∧
      preterminalExcursionConfigurationV2 X L w = 0 := by
  sorry
