-- Prove2me | solution 1 for Young.Hybrid.continuous_famG
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:36.323196+00:00
-- url     : https://prove2.me/submissions/201a40bd-004a-4ab0-ad90-03e30171ffdd

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_76.hex_c8.Thm_Young_Hybrid_continuous_lamTheta
import Mathlib

/-!
# Monotonicity of `Δ` in `N` (Young's Lemma 2.1)

If `Ps` is a set of primes `p ≥ P`, none dividing `k`, with `|Ps| log P ≥ 2 (log Q + 2 log N)`, and
`Δ(Q, k, T, Np) ≤ D` for every `p ∈ Ps`, then `Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime`).

The proof is Young's (after Forti–Viola and Heath-Brown): average over `p ∈ Ps`; the moduli `q`
divisible by `p` and the pairs with `p ∣ ab` are rare and cost at most `Δ(Q, k, T, N)/2`; for the
others, `(a, b) ↦ (pa, b)` maps the pairs of size `N` to pairs of size `Np`, and
`λ(pa, b) = ψ(p) p^{it} λ(a, b)` with `|ψ(p) p^{it}| = 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-! ### Counting prime divisors -/



/-! ### Multiplying `a` by a prime -/

















/-! ### The argument -/



variable {Θ : ThetaSel}





















end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

theorem solution (Q : ℝ) (k : ℕ) (N : ℝ) (γ : ℕ × ℕ → ℂ) :
    Continuous (famG Θ Q k N γ) := by
  unfold famG
  exact continuous_finsetSum _ fun q _ ↦ continuous_finsetSum _ fun χ _ ↦
    continuous_finsetSum _ fun θ _ ↦ ((continuous_finsetSum _ fun p _ ↦
      continuous_const.mul (continuous_lamTheta Θ χ θ p)).norm.pow 2)
