-- Prove2me | Theorems.hex_3b.hex_5a.Thm_Young_Hybrid_sum_moebius_gcd_eq
-- name    : Young.Hybrid.sum_moebius_gcd_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:49.115857+00:00
-- url     : https://prove2.me/theorems/3b5ae0dc-287b-5bc7-ad19-3bb73130fcaa
-- title:
--   Mobius fixes a gcd
-- statement:
--   **Möbius fixes a gcd**: $Σ_{g, e \le  B} \mu (e) 1[ge \mid  n] H(g) = H(n)$ for $1 \le  n \le  B$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInftyGcd`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyGcd.lean#L24-L64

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
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_moebius_gcd_eq {n B : ℕ} (hn : n ≠ 0) (hnB : n ≤ B) (H : ℕ → ℂ) :
    ∑ g ∈ Icc 1 B, ∑ e ∈ Icc 1 B, (μ e : ℂ) * (if g * e ∣ n then H g else 0) = H n := by sorry
