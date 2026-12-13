-- Prove2me | Theorems.hex_15.hex_a0.Thm_Erdos910_Rudin_Plane_resolve
-- name    : Erdos910.Rudin.Plane.resolve
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:48.517409+00:00
-- url     : https://prove2.me/theorems/15a0dfe6-8692-5291-ae86-fab518095e9c
-- title:
--   Shrinking a box away from a point (Rudin's Y(U))
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *box* $(a, b) \times C$ in the coordinates of a section $U$ (`Box`) is the region $\varphi_k((a,b) \times C)$, where $i < a < b < j+1$ and $C$ is relatively open in $H_U$ (`Ok`). Its ends are $\varphi_k(\{a\} \times C)$ and $\varphi_k(\{b\} \times C)$, and it is in $G(S)$ (`GB`) when $S$ misses its ends and the box minus $S$ splits into two disjoint sets, open in $I$, whose closures contain the left and the right end. Let $S$ be closed, the box $\beta = (a, b) \times C$ be in $G(S)$, and $q = \varphi(x, y) \notin S$ with $x \in [a, b]$ and $y \in C$. Let $F$ be finite with $y \notin F$. Then there is a box $\beta' = (a', b') \times C'$ in $G(S)$ with $C'$ closed, $y \in C' \subseteq C$, $C' \cap F = \emptyset$, $a \le a' < b' \le b$ and $x \notin [a', b']$.
--
--   _Role:_ the box form of Rudin's construction of $Y(U)$ in Lemma 3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Boxes.lean#L478-L740

import Mathlib
import Definitions.hex_e1.hex_f1.Def_Rudin_Continuum_Boxes

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

theorem Erdos910.Rudin.Plane.resolve (hSc : IsClosed S) (hβ : β.Ok U) (hG : GB U S β) {x y : ℝ}
    (hx : x ∈ Icc β.a β.b) (hy : y ∈ β.C) (hq : (stage U.k).φ (x, y) ∉ S) {F : Set ℝ}
    (hF : F.Finite) (hyF : y ∉ F) :
    ∃ β' : Box, β'.Ok U ∧ GB U S β' ∧ IsClosed β'.C ∧ y ∈ β'.C ∧ β'.C ⊆ β.C ∧
      Disjoint β'.C F ∧ β.a ≤ β'.a ∧ β'.b ≤ β.b ∧ x ∉ Icc β'.a β'.b := by sorry
