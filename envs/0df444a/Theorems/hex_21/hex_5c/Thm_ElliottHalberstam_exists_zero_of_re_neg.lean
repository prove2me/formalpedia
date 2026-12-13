-- Prove2me | Theorems.hex_21.hex_5c.Thm_ElliottHalberstam_exists_zero_of_re_neg
-- name    : ElliottHalberstam.exists_zero_of_re_neg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:04:23.226235+00:00
-- url     : https://prove2.me/theorems/215c2e02-4e25-5df8-b294-60699cf550f8
-- title:
--   A negative value forces a real zero
-- statement:
--   Let $\chi$ is a non-principal real Dirichlet character modulo $q$ (that is, $\chi \ne 1$ and $\chi^2 = 1$). If $\beta > 0$ and $\operatorname{Re} L(\beta, \chi) < 0$, then there is $\beta_1$ with
--   $$\beta < \beta_1 < 1 \qquad\text{and}\qquad L(\beta_1, \chi) = 0.$$
--
--   _Role:_ an intermediate-value argument used in the proof of Siegel's theorem.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelRealZeros.lean#L90-L117

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_zero_of_re_neg {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) (hneg : (LFunction χ β).re < 0) :
    ∃ β₁ : ℝ, β < β₁ ∧ β₁ < 1 ∧ LFunction χ β₁ = 0 := by sorry
