-- Prove2me | solution 1 for Young.Hybrid.theorem15_prime_of_theorem15
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:42:33.028716+00:00
-- url     : https://prove2.me/submissions/051c46d6-20f4-4de9-932d-0af62cf81416

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Mathlib

/-!
# Young's hybrid large sieve: definitions and statements

M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024),
arXiv 2208.03358. For `Q, T, N ≥ 1` (reals) and an integer `k ≥ 1`, Young's norm (1.3) is

`Δ(Q, k, T, N) = max_{‖α‖ = 1} ∫_{T/2 ≤ |t| ≤ T} ∑*_{Q/2 < q ≤ Q, (q,k)=1} ∑_{θ mod k}
    |∑_{N/2 < ab ≤ N, (a,b)=1} α_{a,b} λ_{χθ,t}(a, b)|² dt`,
`λ_{ψ,t}(a, b) = ψ(a) \bar ψ(b) (a/b)^{it}`,

`χ` running over the primitive characters mod `q`. We never take the maximum: `YoungBound Q k T N D`
says `Δ(Q, k, T, N) ≤ D`, that is, the integral is at most `D ‖α‖²` for every `α`. The maxima
`Δ'` (1.8) and `\bar Δ` (1.9) of the paper become hypotheses of the same shape
(`DeltaPrimeBound`, `DeltaPrimeBarBound`), so no supremum (and no boundedness proof) is needed.

The arXiv text prints the `t`-range of (1.3) both as `T/2 ≤ t ≤ T` and `|t| ≤ T`; we use the dyadic
range `T/2 ≤ |t| ≤ T`.

* `Young.Hybrid.Theorem11`: Young's Theorem 1.1, `Δ ≪_ε (QkTN)^ε (Q²kT + N)`.
* `Young.Hybrid.Theorem15`, `Young.Hybrid.Theorem16`: the two recursive estimates (Theorems 1.5
  and 1.6), from which the paper deduces Theorem 1.1 in its Section 2.
-/

open Finset

namespace Young.Hybrid





































theorem rpow_neg_le_one {Q T : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) {ε : ℝ}
    (hε : 0 < ε) : (Q * k * T) ^ (-ε) ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ Q * k * T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ hk') hT
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)





end Young.Hybrid



open Finset
open Young
open Young.Hybrid

theorem solution (h : Theorem15) : Theorem15' allΘ := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨C, hC, fun Q T N k hQ hk hT hN hAN ↦ hb Q T N k hQ hk hT hN ?_⟩
  have := rpow_neg_le_one hQ hk hT hε
  have hA : 0 ≤ Q ^ 2 * k * T := by positivity
  nlinarith
