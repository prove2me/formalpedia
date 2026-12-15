-- Prove2me | Theorems.hex_25.hex_eb.Thm_Young_Hybrid_sum_theta_le
-- name    : Young.Hybrid.sum_theta_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:58.328879+00:00
-- url     : https://prove2.me/theorems/25ebcb15-57b0-541f-a20b-28335173eb98
-- title:
--   Characters mod k are lifts of primitive characters
-- statement:
--   Every $\theta $ mod $k$ is a lift of a primitive character mod a divisor of $k$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Reduction`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Reduction.lean#L59-L80

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory Real
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_theta_le {k : ℕ} (hk : k ≠ 0) (G : DirichletCharacter ℂ k → ℝ) (hG : ∀ θ, 0 ≤ G θ) :
    ∑ θ, G θ ≤ ∑ j ∈ k.divisors, ∑ ψ : DirichletCharacter ℂ j with ψ.IsPrimitive,
      G (liftChar k ⟨j, ψ⟩) := by sorry
