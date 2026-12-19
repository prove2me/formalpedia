-- Prove2me | Theorems.hex_40.hex_0f.Thm_BorsukRetracts_isANR_compact_iff_metric
-- name    : BorsukRetracts.isANR_compact_iff_metric
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:45:27.649121+00:00
-- url     : https://prove2.me/theorems/400f1d15-62e3-5bed-9f5e-bfb726c14fd0
-- title:
--   Equivalence of $ANR(\mathfrak{C})$ and $ANR(\mathfrak{M})$ for compacta
-- statement:
--   For any compact metrizable space $X$, $X \in \mathrm{ANR}(\mathfrak{C})$ if and only if $X \in \mathrm{ANR}(\mathfrak{M})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter V.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic

namespace BorsukRetracts
theorem isANR_compact_iff_metric {X : Type} [TopologicalSpace X]
    (hX : ClassCompactMetrizable X) :
    IsANR ClassCompactMetrizable.{0} X ↔ IsANR ClassMetrizable.{0} X := by
  sorry
end BorsukRetracts
