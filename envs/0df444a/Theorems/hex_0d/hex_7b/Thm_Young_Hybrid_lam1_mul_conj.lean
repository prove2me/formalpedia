-- Prove2me | Theorems.hex_0d.hex_7b.Thm_Young_Hybrid_lam1_mul_conj
-- name    : Young.Hybrid.lam1_mul_conj
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:58.288611+00:00
-- url     : https://prove2.me/theorems/0d7b705f-26b0-56bf-956f-8c3711000bef
-- title:
--   Product of a twisted coefficient and a conjugate
-- statement:
--   $\lambda _{\psi ,t}(x) \bar{\lambda _{\psi ,t}(y)} = \psi (a_1b_2) \bar{\psi (a_2b_1)} e^{it(log a_1b_2 - log a_2b_1)}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Orthogonality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Orthogonality.lean#L49-L72

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.lam1_mul_conj {m : ℕ} (ψ : DirichletCharacter ℂ m) (t : ℝ) {x y : ℕ × ℕ}
    (hx1 : 1 ≤ x.1) (hx2 : 1 ≤ x.2) (hy1 : 1 ≤ y.1) (hy2 : 1 ≤ y.2) :
    lam1 ψ t x * (starRingEnd ℂ) (lam1 ψ t y) =
      ψ (x.1 * y.2 : ℕ) * (starRingEnd ℂ) (ψ (y.1 * x.2 : ℕ)) *
        Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
          Complex.I) := by sorry
