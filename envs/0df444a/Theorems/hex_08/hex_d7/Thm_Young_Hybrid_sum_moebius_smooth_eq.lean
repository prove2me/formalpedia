-- Prove2me | Theorems.hex_08.hex_d7.Thm_Young_Hybrid_sum_moebius_smooth_eq
-- name    : Young.Hybrid.sum_moebius_smooth_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:10.055512+00:00
-- url     : https://prove2.me/theorems/08d7527c-0972-5b78-9d6c-a7c69a28383a
-- title:
--   Moebius identity over smooth divisors
-- statement:
--   **The key identity.** For $g, D \ne  0$ and any $G : \mathbb N \to  \mathbb C$, $\sum _{d \mid  g} \mu (d) \sum _{r \mid  D, r \mid  g^\infty } [dr \mid  D] G(dr) = G(1)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GcdParam`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/GcdParam.lean#L77-L153

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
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

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_moebius_smooth_eq {g D : ℕ} (hg : g ≠ 0) (hD : D ≠ 0) (G : ℕ → ℂ) :
    ∑ d ∈ g.divisors, ∑ r ∈ smoothDivisors g D,
      (if d * r ∣ D then (μ d : ℂ) * G (d * r) else 0) = G 1 := by sorry
