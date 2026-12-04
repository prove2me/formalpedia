-- Prove2me | Theorems.hex_0d.hex_0b.Thm_PNPMission_sdp_central_cut_subset
-- name    : PNPMission.sdp_central_cut_subset
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T13:31:03.654751+00:00
-- url     : https://prove2.me/theorems/0d0b2b97-cfd8-5bd1-940d-6694cd22ccc7
-- title:
--   Central-cut ellipsoid step: the cut half of an ellipsoid lies in the next ellipsoid
-- statement:
--   Let $k\ge2$, let $E(c,L)=\{c+Lv : v\cdot v\le1\}$ be an ellipsoid in $\mathbb R^k$ with centre $c$ and matrix $L$, and let $a\in\mathbb R^k$ with $a^{\top}L\neq0$. The part of $E(c,L)$ in the half-space $\{x : a\cdot(x-c)\le0\}$ through the centre is contained in the next ellipsoid $E(c',L')$ of the central-cut ellipsoid method, where $c'$ = `nextCenter k c a L` and $L'$ = `nextMatrix k a L` are given by the standard update with $\alpha=k/\sqrt{k^2-1}$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidMethod.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Definitions.hex_69.hex_2b.Def_PNPMission_SDP_EllipsoidMethod
open Matrix MeasureTheory PNPMission.Ellipsoid

theorem PNPMission.sdp_central_cut_subset {k : ℕ} (hk : 2 ≤ k) (c a : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ)
    (hg : a ᵥ* L ≠ 0) :
    ell c L ∩ {x | a ⬝ᵥ (x - c) ≤ 0} ⊆ ell (nextCenter k c a L) (nextMatrix k a L) := by sorry
