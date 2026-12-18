-- Prove2me | Theorems.hex_0d.hex_43.Thm_BorsukRetracts_isRetract_trans
-- name    : BorsukRetracts.isRetract_trans
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:56:17.084583+00:00
-- url     : https://prove2.me/theorems/0d4312f2-fcf8-5af7-bdb7-f986d7b45318
-- title:
--   Transitivity of retracts
-- statement:
--   If $B \subseteq A \subseteq X$, $B$ is a retract of $A$, and $A$ is a retract of $X$, then $B$ is a retract of $X$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter I.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension

namespace BorsukRetracts
theorem isRetract_trans {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hBA : B ⊆ A)
    (hB : IsRetract {a : A | a.1 ∈ B}) (hA : IsRetract A) : IsRetract B := by
  sorry
end BorsukRetracts
