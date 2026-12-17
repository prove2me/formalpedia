-- Prove2me | Theorems.hex_07.hex_98.Thm_Young_Hybrid_dualBound_of_sideSieve
-- name    : Young.Hybrid.dualBound_of_sideSieve
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:28.880014+00:00
-- url     : https://prove2.me/theorems/07987c86-8d09-5925-933b-f7c4d8151671
-- title:
--   The dual bound from a side sieve on dyadic T
-- statement:
--   **The dual bound from a side sieve on $dyadic T$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualLimit`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualLimit.lean#L118-L172

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_98.hex_e3.Def_Young_Hybrid_DualLimit
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_b0.hex_fa.Def_Young_Hybrid_SideYoung
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {k : ℕ}

theorem Young.Hybrid.dualBound_of_sideSieve {Qs : Finset ℕ} {T N : ℝ} {Λ : Kern k}
    (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) {D : ℝ}
    (h : SideSieve (famSet Qs k) (dyadic T) (fun x t p ↦ Λ x.1 x.2.1 x.2.2 t p) (pairs N) D) :
    DualBound Qs k T N Λ D := by sorry
