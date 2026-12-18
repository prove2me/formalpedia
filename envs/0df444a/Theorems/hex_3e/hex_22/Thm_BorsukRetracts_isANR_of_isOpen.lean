-- Prove2me | Theorems.hex_3e.hex_22.Thm_BorsukRetracts_isANR_of_isOpen
-- name    : BorsukRetracts.isANR_of_isOpen
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T13:20:13.376744+00:00
-- url     : https://prove2.me/theorems/3e22990e-a431-5cec-b6b6-b886909101d0
-- title:
--   Open subsets of $ANR(\mathfrak{M})$ spaces are $ANR(\mathfrak{M})$
-- statement:
--   Any open subset $U$ of an $\mathrm{ANR}(\mathfrak{M})$ space $Y$ is itself $\mathrm{ANR}(\mathfrak{M})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter IV.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
universe u v

namespace BorsukRetracts
theorem isANR_of_isOpen {Y : Type u} [TopologicalSpace Y]
    (hY : IsANR ClassMetrizable.{u} Y) {U : Set Y} (hU : IsOpen U) :
    IsANR ClassMetrizable.{u} U := by
  sorry
end BorsukRetracts
