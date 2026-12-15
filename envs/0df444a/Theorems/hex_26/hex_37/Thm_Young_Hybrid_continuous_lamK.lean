-- Prove2me | Theorems.hex_26.hex_37.Thm_Young_Hybrid_continuous_lamK
-- name    : Young.Hybrid.continuous_lamK
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.05228+00:00
-- url     : https://prove2.me/theorems/26376e74-e25b-52d9-9956-1f423b96bcff
-- title:
--   Continuity of the family coefficients
-- statement:
--   For a selection $\Theta$, characters $\chi\bmod q$, $\theta\bmod k$ and a pair $x$, the coefficient $t\mapsto\lambda_K(\Theta,k,q,\chi,\theta;t,x)$ is continuous.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Duality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Duality.lean#L107-L109

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.continuous_lamK (Θ : ThetaSel) (k : ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (x : ℕ × ℕ) : Continuous fun t ↦ lamK Θ k q χ θ t x := by sorry
