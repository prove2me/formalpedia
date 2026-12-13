-- Prove2me | Theorems.hex_27.hex_b7.Thm_Erdos910_Rudin_exit_point
-- name    : Erdos910.Rudin.exit_point
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:58.73443+00:00
-- url     : https://prove2.me/theorems/27b7f7fa-17a8-5d11-8ec8-1f47208c957d
-- title:
--   Exit point
-- statement:
--   Let $g$ be continuous on the interval between $a$ and $b$, $U$ a set that agrees with an open set along $g$, and $S_c$ closed with $\overline U \cap S_c \subseteq U$ along $g$. If $g(a) \in U \cap S_c$ and $g(b) \notin U \cap S_c$, then the path leaves $S_c$ while still inside $U$: there is $p$ between $a$ and $b$ with $g(p) \in U \setminus S_c$ and $g(x) \in U$ for all $x$ between $a$ and $p$.
--
--   _Role:_ used in Case 2(ii).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2Tools.lean#L76-L100

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {X : Type} [TopologicalSpace X]

theorem Erdos910.Rudin.exit_point {g : ℝ → X} {a b : ℝ} (hg : ContinuousOn g (uIcc a b))
    {U O Sc : Set X} (hO : IsOpen O) (hUO : ∀ x ∈ uIcc a b, g x ∈ U ↔ g x ∈ O)
    (hSc : IsClosed Sc) (hcl : ∀ x ∈ uIcc a b, g x ∈ closure U → g x ∈ Sc → g x ∈ U)
    (ha : g a ∈ U) (haS : g a ∈ Sc) (hb : ¬ (g b ∈ U ∧ g b ∈ Sc)) :
    ∃ p ∈ uIcc a b, g p ∈ U ∧ g p ∉ Sc ∧ ∀ x ∈ uIcc a p, g x ∈ U := by sorry
