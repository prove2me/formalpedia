-- Prove2me | Theorems.hex_00.hex_e9.Thm_BorsukRetracts_isAR_hilbertCube
-- name    : BorsukRetracts.isAR_hilbertCube
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:27:12.967745+00:00
-- url     : https://prove2.me/theorems/00e9a1c7-3c02-5253-951e-400d32528500
-- title:
--   The Hilbert cube $Q = [0,1]^{\mathbb{N}}$ is $AR(\mathfrak{M})$
-- statement:
--   The Hilbert cube $Q = [0,1]^{\mathbb{N}}$ is an absolute retract for metrizable spaces ($\mathrm{AR}(\mathfrak{M})$).
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter V.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic

namespace BorsukRetracts
theorem isAR_hilbertCube : IsAR ClassMetrizable.{0} HilbertCube := by
  sorry
end BorsukRetracts
