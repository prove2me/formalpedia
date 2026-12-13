-- Prove2me | Theorems.hex_26.hex_b7.Thm_MindUploadingTheory_functional_numerical_error_budget
-- name    : MindUploadingTheory.functional_numerical_error_budget
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:15:36.217639+00:00
-- url     : https://prove2.me/theorems/26b7e4e4-2cff-5283-9d82-901431cce924
-- title:
--   Model error, local discretization and rounding compose into a functional guarantee
-- statement:
--   For any finite-dimensional or infinite-dimensional real normed state space, independently certified local defect, model mismatch, roundoff, initial error and Lipschitz readout yield the explicit finite-grid functional bound. The expression remains valid at L=0, N=0 or h=0 without division.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicit mathematical extension dated 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Exact assumptions and limits are reproduced in the mission.

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators

namespace MindUploadingTheory

theorem functional_numerical_error_budget
    {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Z]
    (N : ℕ) (h L C delta round e0 K : ℝ)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hC : 0 ≤ C) (hd : 0 ≤ delta)
    (hr : 0 ≤ round) (he0 : 0 ≤ e0) (hK : 0 ≤ K)
    (f fhat : ℕ → E → E) (x xhat noise : ℕ → E) (g : E → Z)
    (hLip : ∀ n, n < N → ∀ a b, ‖f n a - f n b‖ ≤ L*‖a-b‖)
    (hmodel : ∀ n, n < N → ‖f n (xhat n) - fhat n (xhat n)‖ ≤ delta)
    (hloc : ∀ n, n < N → ‖x (n+1) - x n - h • f n (x n)‖ ≤ C*h^2)
    (hupdate : ∀ n, n < N → xhat (n+1) = xhat n + h • fhat n (xhat n) + noise n)
    (hround : ∀ n, n < N → ‖noise n‖ ≤ round)
    (hinit : ‖x 0 - xhat 0‖ ≤ e0)
    (hg : ∀ a b, dist (g a) (g b) ≤ K*‖a-b‖) :
    dist (g (x N)) (g (xhat N)) ≤
      K * ((1+h*L)^N * e0 + (C*h^2+h*delta+round) *
        ∑ j ∈ Finset.range N, (1+h*L)^j) := by sorry

end MindUploadingTheory
