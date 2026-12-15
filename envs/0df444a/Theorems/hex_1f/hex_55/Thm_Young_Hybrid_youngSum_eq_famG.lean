-- Prove2me | Theorems.hex_1f.hex_55.Thm_Young_Hybrid_youngSum_eq_famG
-- name    : Young.Hybrid.youngSum_eq_famG
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:03.10186+00:00
-- url     : https://prove2.me/theorems/1f55c0be-31fb-58ad-96b0-f0683d4bf5dc
-- title:
--   Young's sum as an integral over a dyadic range
-- statement:
--   The sum in Young's theorem equals $\int_{T/2\le|t|\le T} G(\Theta,Q,k,N,\gamma;t)\,dt$, where $G$ is the pointwise family sum.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoN`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoN.lean#L155-L156

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem Young.Hybrid.youngSum_eq_famG (Q : ℝ) (k : ℕ) (T N : ℝ) (γ : ℕ × ℕ → ℂ) :
    youngSum Θ Q k T N γ = ∫ t in dyadic T, famG Θ Q k N γ t := by sorry
