-- Prove2me | Theorems.hex_32.hex_f4.Thm_Erdos910_Rudin_isPreconnected_of_forall_separator
-- name    : Erdos910.Rudin.isPreconnected_of_forall_separator
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:09.740465+00:00
-- url     : https://prove2.me/theorems/32f47dbc-83fa-5c61-997f-94b503dbef12
-- title:
--   Meeting every separator forces connectedness
-- statement:
--   In a completely normal space, let $K$ be closed and $N \subseteq K$. If $N$ meets every separator of $K$, then $N$ is preconnected. No density is needed.
--
--   A *separator* (Rudin's separating set) of $K$ is a closed $F \subseteq K$ such that $K \setminus F$ is not connected (`IsSeparator`).
--
--   _Role:_ the criterion used to show that Rudin's set $M$ is connected.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Separators.lean#L41-L72

import Mathlib
import Definitions.hex_8a.hex_a2.Def_Rudin_Separators

open Set Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [TopologicalSpace E]

theorem Erdos910.Rudin.isPreconnected_of_forall_separator [T5Space E] {K N : Set E} (hK : IsClosed K)
    (hNK : N ⊆ K) (h : ∀ F, IsSeparator K F → (N ∩ F).Nonempty) : IsPreconnected N := by sorry
