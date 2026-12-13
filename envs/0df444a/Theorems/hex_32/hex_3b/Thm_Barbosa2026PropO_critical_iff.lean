-- Prove2me | Theorems.hex_32.hex_3b.Thm_Barbosa2026PropO_critical_iff
-- name    : Barbosa2026PropO.critical_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:02:33.82579+00:00
-- url     : https://prove2.me/theorems/323b4f59-1d17-5b1b-9fb5-657afea5151e
-- title:
--   Characterization of critical k-digraphs
-- statement:
--   A k-digraph is critical iff it has Property O, no isolated vertices, and loses Property O when any one diedge is removed.
-- source:
--   R. P. Barbosa, The minimum number of edges in 3-digraphs with Property O, arXiv:2612.16926 (2026), Section 2

import Definitions.hex_af.hex_05.Def_Barbosa2026PropO_Defs
import Mathlib

namespace Barbosa2026PropO

open Finset

theorem critical_iff {α : Type*} [DecidableEq α] (k : ℕ) (V : Finset α)
    (E : Finset (Fin k → α)) :
    IsCritical k V E ↔ IsKDigraph k V E ∧ PropO V E ∧ (∀ v ∈ V, ∃ e ∈ E, ∃ i, e i = v) ∧
      ∀ e ∈ E, ¬ PropO V (E.erase e) := by
  sorry

end Barbosa2026PropO
