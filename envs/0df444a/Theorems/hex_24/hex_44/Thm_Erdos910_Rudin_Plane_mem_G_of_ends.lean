-- Prove2me | Theorems.hex_24.hex_44.Thm_Erdos910_Rudin_Plane_mem_G_of_ends
-- name    : Erdos910.Rudin.Plane.mem_G_of_ends
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:52.203857+00:00
-- url     : https://prove2.me/theorems/2444c005-6701-5585-b2cb-f6aaec71ef29
-- title:
--   A criterion for membership in G(S) by the ends
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). Let $S$ be closed, $O_1, O_2$ disjoint open sets with $I \setminus S \subseteq O_1 \cup O_2$, and $W$ a section with $\operatorname{end}_0(W) \subseteq O_1 \setminus S$ and $\operatorname{end}_1(W) \subseteq O_2 \setminus S$. Then
--   $$W \in G(S).$$
--
--   _Role:_ the usual way to show a section is in $G(S)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/GNonempty.lean#L108-L144

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.mem_G_of_ends {S O₁ O₂ : Set E} (hSc : IsClosed S) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hd : Disjoint O₁ O₂) (hcov : Q.I \ S ⊆ O₁ ∪ O₂) {W : Section Q} (h₀ : W.end0 ⊆ O₁ \ S)
    (h₁ : W.end1 ⊆ O₂ \ S) : W ∈ Q.G S := by sorry
