-- Prove2me | Theorems.hex_2d.hex_42.Thm_Young_Hybrid_h1_of_h2
-- name    : Young.Hybrid.h1_of_h2
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:58.577179+00:00
-- url     : https://prove2.me/theorems/2d427696-1f6e-5410-a97b-7d21c6364cfc
-- title:
--   Young's Proposition 2.6
-- statement:
--   **Young's Proposition 2.6**: Theorem 1.6 and $H2(e)$ give $H1(2 - 1/e)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Props`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Props.lean#L184-L282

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

theorem Young.Hybrid.h1_of_h2 (T16 : Theorem16' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H2 allΘ e) :
    H1 Θ (2 - 1 / e) := by sorry
