-- Prove2me | Theorems.hex_48.hex_75.Thm_Erdos910_Rudin_Plane_exists_B_point
-- name    : Erdos910.Rudin.Plane.exists_B_point
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:12.175094+00:00
-- url     : https://prove2.me/theorems/48755883-a4c2-514e-a255-7699ee8acd62
-- title:
--   Density of B inside boxes
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *box* $(a, b) \times C$ in the coordinates of a section $U$ (`Box`) is the region $\varphi_k((a,b) \times C)$, where $i < a < b < j+1$ and $C$ is relatively open in $H_U$ (`Ok`). Its ends are $\varphi_k(\{a\} \times C)$ and $\varphi_k(\{b\} \times C)$, and it is in $G(S)$ (`GB`) when $S$ misses its ends and the box minus $S$ splits into two disjoint sets, open in $I$, whose closures contain the left and the right end. Let $S$ be closed, the box $(a, b) \times C$ be in $G(S)$, and suppose every section in $G(S)$ meets $B$. Then for every nonempty relatively open $O' \subseteq C$ there are $x \in (a, b)$ and $y \in O'$ with $\varphi_U(x, y) \in B$.
--
--   _Role:_ used to choose points of $B$ in Lemma 3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Tools.lean#L154-L270

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.exists_B_point {S B : Set E} (hSc : IsClosed S) {β : Box} (hβ : β.Ok U)
    (hG : GB U S β) (hlam : ∀ W ∈ Q.G S, (W.carrier ∩ B).Nonempty) {O' : Set ℝ}
    (hO' : RelOpen U O') (hOC : O' ⊆ β.C) {y₀ : ℝ} (hy₀ : y₀ ∈ O') :
    ∃ x y, x ∈ Ioo β.a β.b ∧ y ∈ O' ∧ (stage U.k).φ (x, y) ∈ B := by sorry
