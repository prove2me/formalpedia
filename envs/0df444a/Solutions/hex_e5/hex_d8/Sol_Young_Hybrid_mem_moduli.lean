-- Prove2me | solution 1 for Young.Hybrid.mem_moduli
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:40:21.882714+00:00
-- url     : https://prove2.me/submissions/1aa906a2-fd33-4fb6-a511-27f11c94b020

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

theorem solution {Q : ℝ} {k q : ℕ} (hq : q ∈ moduli Q k) :
    1 ≤ q ∧ (q : ℝ) ≤ Q ∧ Q / 2 < q ∧ Nat.Coprime q k := by
  unfold moduli at hq
  rw [mem_filter, mem_Icc] at hq
  refine ⟨hq.1.1, ?_, hq.2.1, hq.2.2⟩
  have h1 : (q : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hq.1.2
  have h2 : (0 : ℝ) < Q := by
    have : (0 : ℝ) < q := by exact_mod_cast hq.1.1
    by_contra h; push Not at h
    have : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    have := hq.1.2; omega
  exact h1.trans (Nat.floor_le h2.le)
