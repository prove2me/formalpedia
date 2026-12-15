-- Prove2me | Theorems.hex_32.hex_e8.Thm_Young_Hybrid_deltaPrime_aux
-- name    : Young.Hybrid.deltaPrime_aux
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:55.100795+00:00
-- url     : https://prove2.me/theorems/32e85d36-d1b3-50d2-a9b0-67df263c3153
-- title:
--   Common part of Young's Lemmas 2.3 and 2.4
-- statement:
--   The shared part of Lemmas 2.3 and 2.4.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Bootstrap`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Bootstrap.lean#L46-L80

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

theorem Young.Hybrid.deltaPrime_aux {X' R' U' C' : ℝ} {ℓ : ℕ} {B M : ℝ} (hX : 1 ≤ X') (hR : 1 ≤ R')
    (hU : 1 ≤ U') (hC : 1 ≤ C') (hℓ : 1 ≤ ℓ) (hB : X' * R' ^ 2 * ℓ * U' ≤ B) (hM : 0 ≤ M) :
    R' * ℓ * U' * (M / C') ≤ B ^ 3 * M ∧ 1 ≤ R' ^ 2 * ℓ * U' ∧
      X' * (R' ^ 2 * ℓ * U') ≤ B ∧ X' * (M / C') = M * (X' / C') ∧ M / C' ≤ M := by sorry
