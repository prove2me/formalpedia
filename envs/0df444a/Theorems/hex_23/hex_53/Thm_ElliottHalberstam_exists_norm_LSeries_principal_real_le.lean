-- Prove2me | Theorems.hex_23.hex_53.Thm_ElliottHalberstam_exists_norm_LSeries_principal_real_le
-- name    : ElliottHalberstam.exists_norm_LSeries_principal_real_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:55:50.148438+00:00
-- url     : https://prove2.me/theorems/235392e6-d728-52d4-838a-e1c0bcc0a949
-- title:
--   |L(1 + x, χ₀)| ≤ C(1 + log q)/x for 0 < x ≤ 1
-- statement:
--   There is $C \ge 1$ such that for every $q \ge 1$ and every real $0 < x \le 1$,
--   $$|L(1 + x, \chi_0)| \le \frac{C(1 + \log q)}{x},$$
--   where $\chi_0$ is the principal character modulo $q$.
--
--   _Role:_ an input to the lower bounds for $L(s,\chi)$ near $s = 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionLowerBounds.lean#L48-L80

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LSeries_principal_real_le :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (x : ℝ), 0 < x → x ≤ 1 →
      ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) n) (1 + x)‖
        ≤ C * (1 + Real.log q) / x := by sorry
