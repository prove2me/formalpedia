-- Prove2me | Theorems.hex_19.hex_e0.Thm_DerivativeChainShadow_half_angle_budget_four
-- name    : DerivativeChainShadow.half_angle_budget_four
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:44:54.167967+00:00
-- url     : https://prove2.me/theorems/19e07fb1-ff06-4f18-b872-e4c6689a3206
-- title:
--   A half-angle budget implies a four-radius bound for a finite forward path
-- statement:
--   Let n be a natural number and z_0,...,z_n complex points in a disk |z−o|≤R with R≥0. Suppose |e|=1 and Re(e(z_{i+1}−z_i))≥0 for every edge. Put d_i=z_{i+1}−z_i, w_i=|d_i|+Re(e d_i), t_i=Im(e d_i)/w_i, with total real division (division by zero is zero), and Q_half=(1/2)Σ_iΣ_j w_i w_j(t_i−t_j)². IF Q_half≤12R², THEN the total Euclidean path length Σ_i |d_i| is at most 4R. Zero edges, n=0, and R=0 are included. The half-angle budget is an explicit hypothesis, not a consequence established for derivative chains. This is not an unrestricted Q1 or Q2 result.
-- source:
--   Analytic source commit 7f3954afc3c97eab097220e592a81aef57b5ea80, research-results/new-structures/low-curvature-shadow-20261024/RESULT.md. Exact Lean source: submission_sync/new_formal/low_curvature_geometry/paused_20261027/ForwardHalfAngleBudget.lean. Compiler graph and syntax byte spans select source and helpers.

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators
namespace DerivativeChainShadow
end DerivativeChainShadow

theorem DerivativeChainShadow.half_angle_budget_four {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1) (o : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hdisk : ∀ i, ‖z i - o‖ ≤ R)
    (hf : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re)
    (hbudget : (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) *
        (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re) *
        ((e * (z i.succ - z i.castSucc)).im /
            (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) -
          (e * (z j.succ - z j.castSucc)).im /
            (‖z j.succ - z j.castSucc‖ + (e * (z j.succ - z j.castSucc)).re))^2) ≤ 12 * R^2) :
    DerivativeChainPrivate.chainCost z ≤ 4 * R := by sorry
