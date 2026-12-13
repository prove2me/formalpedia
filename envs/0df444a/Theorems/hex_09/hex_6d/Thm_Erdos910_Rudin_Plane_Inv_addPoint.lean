-- Prove2me | Theorems.hex_09.hex_6d.Thm_Erdos910_Rudin_Plane_Inv_addPoint
-- name    : Erdos910.Rudin.Plane.Inv.addPoint
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:16.489818+00:00
-- url     : https://prove2.me/theorems/096d932b-57eb-53f5-a2af-0498381a48c3
-- title:
--   Adding a point keeps the invariant of Lemma 3
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. In the construction of Lemma 3 (states of leaves and chosen points with invariant `Inv`), let slot $m$ be empty, and let $\varphi_U(x, y) \in B$ with $y \in H_U$ in the $m$-th rational interval $\Omega_m$, $x$ strictly inside every leaf over $y$, and no other chosen point at height $y$. Then choosing $(x, y)$ for slot $m$ keeps the invariant and refines the state.
--
--   _Role:_ a bookkeeping step of Lemma 3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Step.lean#L152-L188

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Rudin_Continuum_L3Step

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)
variable {A B U r Ω}

theorem Erdos910.Rudin.Plane.Inv.addPoint {st : St} (hI : Inv A B U r Ω st) {m : ℕ} (hm : st.pt m = none)
    {x y : ℝ} (hB : (stage U.k).φ (x, y) ∈ B) (hy : y ∈ heights U) (hyΩ : y ∈ Om Ω m)
    (hin : ∀ β ∈ st.L, y ∈ β.C → x ∈ Ioo β.a β.b)
    (hu : ∀ m' x', st.pt m' = some (x', y) → x' = x) :
    Inv A B U r Ω ⟨st.L, Function.update st.pt m (some (x, y))⟩ ∧
      Rel st ⟨st.L, Function.update st.pt m (some (x, y))⟩ := by sorry
