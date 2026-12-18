-- Prove2me | Theorems.hex_2e.hex_0f.Thm_BorsukRetracts_isANR_of_isRetract
-- name    : BorsukRetracts.isANR_of_isRetract
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T13:15:09.3463+00:00
-- url     : https://prove2.me/theorems/2e0f4880-171e-55bf-814e-c11bb2fb6ef4
-- title:
--   Retracts of $ANR(\mathfrak{M})$ spaces are $ANR(\mathfrak{M})$
-- statement:
--   Any retract $A$ of an $\mathrm{ANR}(\mathfrak{M})$ space $Y$ is itself $\mathrm{ANR}(\mathfrak{M})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter IV.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
universe u v

namespace BorsukRetracts
theorem isANR_of_isRetract {Y : Type u} [TopologicalSpace Y]
    (hY : IsANR ClassMetrizable.{u} Y) {A : Set Y} (hA : IsRetract A) :
    IsANR ClassMetrizable.{u} A := by
  sorry
end BorsukRetracts
