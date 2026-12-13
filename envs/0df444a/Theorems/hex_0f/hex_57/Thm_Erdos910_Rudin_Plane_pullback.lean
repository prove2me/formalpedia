-- Prove2me | Theorems.hex_0f.hex_57.Thm_Erdos910_Rudin_Plane_pullback
-- name    : Erdos910.Rudin.Plane.pullback
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:12.160655+00:00
-- url     : https://prove2.me/theorems/0f57a2b2-c453-5ac6-aad4-57726741df88
-- title:
--   Points of X_t lift to the next stage
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $X_t = \varphi_t^{-1}(X)$ denotes $X$ in the coordinates of stage $t$ (`pre X t`), and $\mathrm{pt}\,r$, $r \in \mathbb{Z}/3$, are the special points $a, b, c$. If $X \subseteq I$ and $p \in X_t$, then there is $p' \in X_{t+1}$ whose image under the step map from stage $t+1$ to stage $t$ is $p$.
--
--   _Role:_ lets arguments move to finer stages.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L176-L190

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.pullback {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t) :
    ∃ p' ∈ pre X (t + 1), stepOf (base planeHomeomorph) (t + 1) p' = p := by sorry
