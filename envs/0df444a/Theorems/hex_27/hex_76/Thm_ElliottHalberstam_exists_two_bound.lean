-- Prove2me | Theorems.hex_27.hex_76.Thm_ElliottHalberstam_exists_two_bound
-- name    : ElliottHalberstam.exists_two_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:43.93967+00:00
-- url     : https://prove2.me/theorems/2776c5e5-90e5-54c1-8fed-075136859672
-- title:
--   Estermann's inequality for ζ(s)L(s, χ)
-- statement:
--   There is $C > 0$ such that for every $q \ge 1$, every non-principal real character $\chi$ modulo $q$ ($\chi^2 = 1$) and every $7/8 \le \beta < 1$ with $\operatorname{Re}\big(\zeta(\beta)L(\beta,\chi)\big) \le 0$,
--   $$1 - \beta \le C\,q^{\,8(1-\beta)}\,|L(1, \chi)|.$$
--
--   _Role:_ one of the two cases in the proof of Siegel's theorem.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelTheorem.lean#L53-L87

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.exists_two_bound :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (riemannZeta β * LFunction χ β).re ≤ 0 →
      1 - β ≤ C * (q : ℝ) ^ (8 * (1 - β)) * ‖LFunction χ 1‖ := by sorry
