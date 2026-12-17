-- Prove2me | Theorems.hex_20.hex_e2.Thm_Young_Hybrid_offPlus_summand_eq
-- name    : Young.Hybrid.offPlus_summand_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:30.82006+00:00
-- url     : https://prove2.me/theorems/20e21b00-82ba-5362-8949-c9a77097786b
-- title:
--   The O summand at the true gcds
-- statement:
--   **The $O₊$ summand at the true gcds**, for any $B \ge  \lfloor N\rfloor ^2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInftyDetect`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyDetect.lean#L111-L192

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
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.offPlus_summand_eq (w : YWeight) {Q T N : ℝ} {k B : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ)
    (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    (if y.1 * x.2 < x.1 * y.2 then
        α x * conj (α y) * wHat w T (logRatio x y) *
          ∑ d ∈ (crossGcd x y).divisors, (μ d : ℂ) *
            ∑ r ∈ (crossDiff x y).divisors with d * k * r ∣ crossDiff x y,
              (w.w (((crossDiff x y / (k * r) : ℕ) : ℝ) / Q) : ℂ) *
                ((crossDiff x y / (k * r) * k : ℕ) : ℂ)
      else 0) =
      sInfF w Q T k B α (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by sorry
