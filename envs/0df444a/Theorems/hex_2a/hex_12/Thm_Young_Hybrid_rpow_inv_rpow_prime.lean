-- Prove2me | Theorems.hex_2a.hex_12.Thm_Young_Hybrid_rpow_inv_rpow_prime
-- name    : Young.Hybrid.rpow_inv_rpow_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:23.282677+00:00
-- url     : https://prove2.me/theorems/2a125d23-090d-5682-baa6-0f654935f9e0
-- title:
--   (x^{1/e})^e = x
-- statement:
--   $(x^{1/e})^e = x$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Props`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Props.lean#L40-L42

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

theorem Young.Hybrid.rpow_inv_rpow_prime {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) : (x ^ (1 / e)) ^ e = x := by sorry
