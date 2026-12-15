-- Prove2me | Theorems.hex_16.hex_da.Thm_Young_Hybrid_theorem11_of_theta
-- name    : Young.Hybrid.theorem11_of_theta
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:05.985967+00:00
-- url     : https://prove2.me/theorems/16daa1d2-302b-50b3-af8a-5de097c41c3f
-- title:
--   Bootstrap to Theorem 1.1 for a sub-family of characters
-- statement:
--   **The bootstrap for a sub-family $\Theta $.** If Theorems 1.5 and 1.6 hold for $\Delta _\Theta $ (with the full $\bar{\Delta '}$ on the right, as in Young's Section 5) and every bound $H1$, $H2$ for $\Delta _\Theta $ transfers to $\Delta $, then Theorem 1.1 holds. For $\Theta  = prim\Theta $ the transfer is $\Delta  \le  \sum _{j \mid  k} \Delta _prim(Q, j, T, N)$ together with the divisor bound.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Props`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Props.lean#L524-L537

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
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem Young.Hybrid.theorem11_of_theta (T15 : Theorem15' Θ) (T16 : Theorem16' Θ)
    (tr1 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H1 Θ e → H1 allΘ e)
    (tr2 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H2 Θ e → H2 allΘ e) : Theorem11 := by sorry
