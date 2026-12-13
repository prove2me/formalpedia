-- Prove2me | Theorems.hex_1f.hex_28.Thm_Erdos910_Rudin_Plane_line_of_no_bad
-- name    : Erdos910.Rudin.Plane.line_of_no_bad
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:14.011991+00:00
-- url     : https://prove2.me/theorems/1f28ce9a-9013-5331-ae9e-e731d77d8e50
-- title:
--   A subcontinuum without special points is eventually a segment
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $X_t = \varphi_t^{-1}(X)$ denotes $X$ in the coordinates of stage $t$ (`pre X t`), and $\mathrm{pt}\,r$, $r \in \mathbb{Z}/3$, are the special points $a, b, c$. Let $X \subseteq I$ be closed, preconnected and contain none of $a, b, c$, and let $W$ be a section. Then for some stage $t$ the points of $X_t$ over $W$ all lie on one horizontal segment $[c, e] \times \{y\} \subseteq I_{t+1}$.
--
--   _Role:_ the case of no special point in Rudin 1.5 (b).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L378-L423

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.line_of_no_bad {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (W : Section Q) (hbad : ∀ r : Fin 3, pt (base planeHomeomorph) r ∉ X) :
    ∃ t c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y := by sorry
