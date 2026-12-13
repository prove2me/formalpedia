-- Prove2me | Theorems.hex_16.hex_5b.Thm_Erdos910_Rudin_Plane_isSeparator_cut
-- name    : Erdos910.Rudin.Plane.isSeparator_cut
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:43.649246+00:00
-- url     : https://prove2.me/theorems/165bd5ff-81a7-5723-901b-cca01c7be57e
-- title:
--   Vertical cuts separate I
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. Let $L$ be the length of the first stage and $1 < x_0 < L - 1$. Then
--   $$I \cap \varphi_0(\{x_0\} \times [0, 1]) \text{ is a separator of } I.$$
--
--   A *separator* (Rudin's separating set) of $K$ is a closed $F \subseteq K$ such that $K \setminus F$ is not connected (`IsSeparator`).
--
--   _Role:_ shows that separators of $I$ exist (two disjoint ones are needed in Lemma 4).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Separation.lean#L105-L119

import Mathlib
import Definitions.hex_d7.hex_02.Def_Rudin_Continuum_Separation

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains

theorem Erdos910.Rudin.Plane.isSeparator_cut {x₀ : ℝ} (h1 : 1 < x₀) (h2 : x₀ + 1 < (stage 0).L) :
    IsSeparator Q.I (Q.I ∩ (stage 0).cut x₀) := by sorry
