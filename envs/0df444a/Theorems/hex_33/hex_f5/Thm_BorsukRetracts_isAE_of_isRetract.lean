-- Prove2me | Theorems.hex_33.hex_f5.Thm_BorsukRetracts_isAE_of_isRetract
-- name    : BorsukRetracts.isAE_of_isRetract
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:01:52.342935+00:00
-- url     : https://prove2.me/theorems/33f5150f-3a04-5d0b-a2b0-7cbda6aaa696
-- title:
--   Retracts of absolute extensors are absolute extensors
-- statement:
--   Any retract $A$ of an $\mathrm{AE}(\mathfrak{K})$ space $Y$ is itself $\mathrm{AE}(\mathfrak{K})$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter III.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v

namespace BorsukRetracts
theorem isAE_of_isRetract {K : ∀ (X : Type u), [TopologicalSpace X] → Prop}
    {Y : Type v} [TopologicalSpace Y] (hY : IsAE K Y)
    {A : Set Y} (hA : IsRetract A) : IsAE K A := by
  sorry
end BorsukRetracts
