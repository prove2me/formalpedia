-- Prove2me | Theorems.hex_20.hex_4c.Thm_BorsukRetracts_isLocallyContractible_of_isANR
-- name    : BorsukRetracts.isLocallyContractible_of_isANR
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T14:38:51.819351+00:00
-- url     : https://prove2.me/theorems/204ca34a-73d8-5aa7-af75-6692796cf033
-- title:
--   Every $ANR(\mathfrak{M})$ space is locally contractible
-- statement:
--   Every $\mathrm{ANR}(\mathfrak{M})$ space is locally contractible.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter VII.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Homotopy.Basic
universe u v

namespace BorsukRetracts
theorem isLocallyContractible_of_isANR {X : Type u} [TopologicalSpace X]
    (hX : IsANR ClassMetrizable.{u} X) :
    IsLocallyContractible X := by
  sorry
end BorsukRetracts
