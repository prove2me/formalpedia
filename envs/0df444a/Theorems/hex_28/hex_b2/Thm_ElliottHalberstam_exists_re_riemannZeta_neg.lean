-- Prove2me | Theorems.hex_28.hex_b2.Thm_ElliottHalberstam_exists_re_riemannZeta_neg
-- name    : ElliottHalberstam.exists_re_riemannZeta_neg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:04:59.587667+00:00
-- url     : https://prove2.me/theorems/28b282e3-1ad7-5546-a3f1-db96b819a0ce
-- title:
--   ζ is negative just to the left of 1
-- statement:
--   For every $d > 0$ there is a real $\beta$ with
--   $$1 - d < \beta < 1 \qquad\text{and}\qquad \operatorname{Re}\zeta(\beta) < 0.$$
--
--   _Role:_ provides a point where the hypothesis of Estermann's inequality holds.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelRealZeros.lean#L172-L200

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_re_riemannZeta_neg {d : ℝ} (hd : 0 < d) :
    ∃ β : ℝ, 1 - d < β ∧ β < 1 ∧ (riemannZeta β).re < 0 := by sorry
