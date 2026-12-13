-- Prove2me | Theorems.hex_3a.hex_78.Thm_Erdos910_Rudin_Plane_pullback_decode
-- name    : Erdos910.Rudin.Plane.pullback_decode
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:16.361151+00:00
-- url     : https://prove2.me/theorems/3a781516-0982-55a5-82ba-44978446d4a2
-- title:
--   Which lane a lift comes from
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $X_t = \varphi_t^{-1}(X)$ denotes $X$ in the coordinates of stage $t$ (`pre X t`), and $\mathrm{pt}\,r$, $r \in \mathbb{Z}/3$, are the special points $a, b, c$. Stage $n+1$ sits inside stage $n$ through the step map (`stepMap`, `stepOf`): the new strip is folded once and runs as an outgoing lane over the right run and a returning lane back over both runs, with $N \ge 6$ new links in each old link. If $X \subseteq I$ and $p \in X_t$ lies over a run, then there is a lift $p' \in X_{t+1}$ which is either on the outgoing lane ($p_1 \ge m + 1$, $p'_1 \in [1, m']$ and $p'_2 = N p_2 - 1$) or on the returning lane ($p'_1 \in [m' + 1, L' - 1]$ and $p'_2 = 5 - N p_2$).
--
--   _Role:_ locates lifts precisely.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L192-L210

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.pullback_decode {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t)
    (hx : Good (stage t).L (stage t).m p.1) :
    ∃ p' ∈ pre X (t + 1),
      (((stage t).m : ℝ) + 1 ≤ p.1 ∧ p'.1 ∈ Icc (1 : ℝ) (stage (t + 1)).m ∧
        p'.2 = (numN (base planeHomeomorph) (t + 1) : ℝ) * p.2 - 1) ∨
      (p'.1 ∈ Icc (((stage (t + 1)).m : ℝ) + 1) ((stage (t + 1)).L - 1) ∧
        p'.2 = 5 - (numN (base planeHomeomorph) (t + 1) : ℝ) * p.2) := by sorry
