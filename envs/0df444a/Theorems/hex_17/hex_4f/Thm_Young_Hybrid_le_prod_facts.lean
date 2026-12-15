-- Prove2me | Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
-- name    : Young.Hybrid.le_prod_facts
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:06.598218+00:00
-- url     : https://prove2.me/theorems/174fff48-dc66-5f89-a645-9f9615e0230a
-- title:
--   Each parameter is at most QkTN
-- statement:
--   For $Q,k,T,N\ge1$: $1\le QkTN$ and each of $Q,k,T,N$ is at most $QkTN$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Push`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Push.lean#L122-L132

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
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

theorem Young.Hybrid.le_prod_facts {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    1 ≤ Q * k * T * N ∧ Q ≤ Q * k * T * N ∧ (k : ℝ) ≤ Q * k * T * N ∧ T ≤ Q * k * T * N ∧
      N ≤ Q * k * T * N := by sorry
