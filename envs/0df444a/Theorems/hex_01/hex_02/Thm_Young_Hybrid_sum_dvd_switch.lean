-- Prove2me | Theorems.hex_01.hex_02.Thm_Young_Hybrid_sum_dvd_switch
-- name    : Young.Hybrid.sum_dvd_switch
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:52.826985+00:00
-- url     : https://prove2.me/theorems/0102adee-1487-5b67-9bfa-25efa4990b89
-- title:
--   The divisor switch
-- statement:
--   **The divisor switch**: for $D, k \ge  1$, the moduli $q$ with $d \mid  q$ and $qk \mid  D$ correspond to the $r$ with $dkr \mid  D$, via $q = D/(kr)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInfty`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInfty.lean#L360-L414

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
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
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_dvd_switch {D k d : ℕ} (hD : D ≠ 0) (hk : k ≠ 0) (F : ℕ → ℂ) :
    ∑ q ∈ D.divisors with d ∣ q ∧ q * k ∣ D, F q =
      ∑ r ∈ D.divisors with d * k * r ∣ D, F (D / (k * r)) := by sorry
