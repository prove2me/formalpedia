-- Prove2me | Theorems.hex_2e.hex_a3.Thm_Erdos910_Rudin_Plane_side_subset
-- name    : Erdos910.Rudin.Plane.side_subset
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:54.503474+00:00
-- url     : https://prove2.me/theorems/2ea3f3a6-412c-59c8-ae63-df7b7a858d0a
-- title:
--   Near an end in the closure of A, a section lies in A
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Let $A = I \cap O_A$ and $B = I \cap O_B$ be disjoint and relatively open with $U \setminus S = A \cup B$, let $e \in \{i, j+1\}$ and $0 < \varepsilon \le 1/2$, and suppose no point $\varphi_k(x, y)$ with $x \in (i, j+1) \cap (e - \varepsilon, e + \varepsilon)$, $y \in H_U$ lies in $S$. If $\varphi_k(e, y) \in \overline A$ for all $y \in H_U$, then all these points $\varphi_k(x, y)$ lie in $A$.
--
--   _Role:_ controls the two sides of $U \setminus S$ near an end.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/BlockG.lean#L24-L127

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.side_subset {U : Section Q} {S A B OA OB : Set E} (hA : A = Q.I ∩ OA) (hB : B = Q.I ∩ OB)
    (hOA : IsOpen OA) (hOB : IsOpen OB) (hdisj : Disjoint A B) (hAB : U.carrier \ S = A ∪ B)
    {e ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (he : e = U.i ∨ e = U.j + 1)
    (hnoS : ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1) ∩ Ioo (e - ε) (e + ε), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∉ S)
    (hcl : ∀ y ∈ heights U, (stage U.k).φ (e, y) ∈ closure A) :
    ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1) ∩ Ioo (e - ε) (e + ε), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∈ A := by sorry
