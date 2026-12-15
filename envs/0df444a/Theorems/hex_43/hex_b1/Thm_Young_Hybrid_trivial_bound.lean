-- Prove2me | Theorems.hex_43.hex_b1.Thm_Young_Hybrid_trivial_bound
-- name    : Young.Hybrid.trivial_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:09.286708+00:00
-- url     : https://prove2.me/theorems/43b19717-b7ef-5064-8f76-81ca04b7105b
-- title:
--   Young's trivial bound (1.5)
-- statement:
--   **Young's trivial bound (1.5)**: $\Delta _\Theta (Q, k, T, N) \le  6200 (1 + log N)(1 + log T)(Q^2kT\sqrtN + N)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L469-L476

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}
open scoped Classical

theorem Young.Hybrid.trivial_bound {Θ : ThetaSel} {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) :
    YoungBound Θ Q k T N
      (6200 * (1 + Real.log N) * (1 + Real.log T) * (Q ^ 2 * k * T * Real.sqrt N + N)) := by sorry
