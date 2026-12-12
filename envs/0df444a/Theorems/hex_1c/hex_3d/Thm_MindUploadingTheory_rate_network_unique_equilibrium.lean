-- Prove2me | Theorems.hex_1c.hex_3d.Thm_MindUploadingTheory_rate_network_unique_equilibrium
-- name    : MindUploadingTheory.rate_network_unique_equilibrium
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:05:14.252564+00:00
-- url     : https://prove2.me/theorems/1c3d10b4-5be8-5e8a-921c-91f6fb4f8b9e
-- title:
--   The contractive rate network has exactly one equilibrium
-- statement:
--   Under the strict row-gain margin, a unique equilibrium exists in the invariant activity cube.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Assumptions and restricted model are reproduced in the proposal.

import Definitions.hex_78.hex_41.Def_MUT_RateNetwork
open scoped BigOperators

namespace MindUploadingTheory

theorem rate_network_unique_equilibrium (n : ℕ)
    (tau L rho : ℝ) (htau : 0 < tau) (hL : 0 ≤ L)
    (hrho : 0 ≤ rho ∧ rho < 1)
    (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (sigma : ℝ → ℝ)
    (hsigma : ∀ s, 0 ≤ sigma s ∧ sigma s ≤ 1)
    (hLip : ∀ s t, |sigma s - sigma t| ≤ L * |s-t|)
    (hrows : ∀ i, L * (∑ j, |W i j|) ≤ rho) :
    ∃! x : Fin n → ℝ, InRateCube x ∧ ∀ i, rateVector tau W b sigma x i = 0 := by sorry

end MindUploadingTheory
