-- Prove2me | Theorems.hex_41.hex_bd.Thm_ElliottHalberstam_twist_mul
-- name    : ElliottHalberstam.twist_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:41:08.701768+00:00
-- url     : https://prove2.me/theorems/41bdd429-417e-5188-aff3-fd2f3d55509d
-- title:
--   Twisting by a character is multiplicative for Dirichlet convolution
-- statement:
--   For a Dirichlet character $\chi$ modulo $q$ and arithmetic functions $f, g : \mathbb{N} \to \mathbb{R}$, with $(\chi f)(n) = \chi(n) f(n)$ (`twist`),
--   $$\chi\,(f * g) = (\chi f) * (\chi g),$$
--   where $*$ is Dirichlet convolution.
--
--   _Role:_ lets character sums of convolutions be split as in Vaughan's identity.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/TypeI.lean#L35-L45

import Mathlib
import Definitions.hex_7e.hex_84.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}

theorem ElliottHalberstam.twist_mul (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) :
    twist χ (f * g) = twist χ f * twist χ g := by sorry
