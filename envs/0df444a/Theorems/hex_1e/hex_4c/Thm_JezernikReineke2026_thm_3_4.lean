-- Prove2me | Theorems.hex_1e.hex_4c.Thm_JezernikReineke2026_thm_3_4
-- name    : JezernikReineke2026.thm_3_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:56:36.777312+00:00
-- url     : https://prove2.me/theorems/1e4c5240-0f5d-5d62-84bb-4bb73659976a
-- title:
--   Theorem 3.4: optimal expansion along suitable dimensions
-- statement:
--   Let k >= 2 and let n_i tend to infinity. Assume that along the indices with n_i = 2 d_i even, d_i {eps_opt d_i} tends to infinity. Then the probability that a random k-tuple in Mat_{n_i}(F_q) is not an eps_opt-dimension expander tends to 0.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.3, Theorem 3.4

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem thm_3_4 (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (hk : 2 ≤ k)
    (n : ℕ → ℕ) (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hcond : ∀ M : ℝ, ∀ᶠ i in Filter.atTop, Even (n i) →
      M ≤ ((n i : ℝ) / 2) * Int.fract (epsOpt k * ((n i : ℝ) / 2))) :
    Filter.Tendsto (fun i => failProb F k (n i) (epsOpt k)) Filter.atTop (nhds 0) := by
  sorry

end JezernikReineke2026
