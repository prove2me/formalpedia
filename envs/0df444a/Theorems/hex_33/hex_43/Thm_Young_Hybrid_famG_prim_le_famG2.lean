-- Prove2me | Theorems.hex_33.hex_43.Thm_Young_Hybrid_famG_prim_le_famG2
-- name    : Young.Hybrid.famG_prim_le_famG2
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:34.618616+00:00
-- url     : https://prove2.me/theorems/334357c3-6ad5-5f12-9593-213be0e92b8a
-- title:
--   Primitive family is bounded by the two-variable family
-- statement:
--   For $k\ge1$, every real $t$ and coefficients $\alpha$, $$G_{\mathrm{prim}}(Q,k,N,\alpha;t)\le G_2(Q,k,N,\alpha;t).$$
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Delta2`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Delta2.lean#L77-L122

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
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

open Finset MeasureTheory
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.famG_prim_le_famG2 {Q N : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    famG primΘ Q k N α t ≤ famG2 Q k N α t := by sorry
