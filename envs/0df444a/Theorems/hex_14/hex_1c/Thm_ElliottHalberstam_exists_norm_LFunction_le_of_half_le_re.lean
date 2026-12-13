-- Prove2me | Theorems.hex_14.hex_1c.Thm_ElliottHalberstam_exists_norm_LFunction_le_of_half_le_re
-- name    : ElliottHalberstam.exists_norm_LFunction_le_of_half_le_re
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:59:27.876035+00:00
-- url     : https://prove2.me/theorems/141c4edb-6435-5592-8625-cdaf3b520eae
-- title:
--   A polynomial bound for periodic L-functions
-- statement:
--   There is $K > 0$ such that for every $q \ge 1$ and every $\Phi : \mathbb{Z}/q \to \mathbb{C}$ with $\sum_i \Phi(i) = 0$ and $|\Phi(i)| \le 1$,
--   $$|L(s, \Phi)| \le K\,q\,|s| \qquad \text{for all } \operatorname{Re} s \ge \tfrac12.$$
--
--   _Role:_ the size bound for $L$-functions on the circle used in Estermann's argument.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionStrip.lean#L184-L195

import Mathlib
import Definitions.hex_64.hex_4b.Def_EH_LFunctionStrip

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LFunction_le_of_half_le_re :
    ∃ K > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (Φ : ZMod q → ℂ), ∑ i, Φ i = 0 → (∀ i, ‖Φ i‖ ≤ 1) →
      ∀ s : ℂ, 1 / 2 ≤ s.re → ‖ZMod.LFunction Φ s‖ ≤ K * q * ‖s‖ := by sorry
