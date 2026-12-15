-- Prove2me | solution 1 for Young.Hybrid.sum_sum_pairs_dvd_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:37.594863+00:00
-- url     : https://prove2.me/submissions/96e6ed71-fd96-430d-826b-8a7158b5ca75

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_84.hex_f2.Thm_Young_Hybrid_card_primes_dvd_mul_log_le
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Mathlib

/-!
# Monotonicity of `Δ` in `Q` (Young's Lemma 2.2)

If `Ps` is a set of primes `p ≥ P > 2`, none dividing `k`, with
`|Ps| log P ≥ 2 (log N + 2 log Q)`, and `Δ(Qp, k, T, N) ≤ D` for every `p ∈ Ps`, then
`Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime_Q`).

The proof is Young's, in the dual form: average over `p ∈ Ps`; the pairs with `p ∣ ab` and the
moduli with `p ∣ q` are rare and cost at most `Δ(Q, k, T, N)/2`; for the rest, fix one primitive
`ψ` mod `p`.  Multiplying by `ψ(a) \bar ψ(b)` (of modulus `1` when `p ∤ ab`) turns `λ_{χθ}` into
`λ_{(χψ)θ}`, and `(q, χ) ↦ (qp, χψ)` maps the family at level `Q` injectively into the family at
level `Qp` (`isPrimitive_prodChar`, `prodChar_injective_left`).  Unlike Young, we need only one
`ψ` for each `p`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {k : ℕ} {Θ : ThetaSel}

/-! ### Generalities on the family -/













/-! ### Twisting by `ψ` mod `p` -/















/-! ### The argument -/





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ} {Θ : ThetaSel}

/-- On average over `p ∈ Ps`, the part of a sum over pairs with `p ∣ ab` is small. -/
theorem solution {N P : ℝ} (hP : 1 < P) (Ps : Finset ℕ) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpP : ∀ p ∈ Ps, P ≤ p) (W : ℕ × ℕ → ℝ) (hW : ∀ x, 0 ≤ W x) :
    ∑ p ∈ Ps, ∑ x ∈ (pairs N).filter (fun x ↦ p ∣ x.1 * x.2), W x ≤
      Real.log N / Real.log P * ∑ x ∈ pairs N, W x := by
  classical
  have hlogP : 0 < Real.log P := Real.log_pos hP
  rw [mul_sum]
  calc ∑ p ∈ Ps, ∑ x ∈ (pairs N).filter (fun x ↦ p ∣ x.1 * x.2), W x
      = ∑ x ∈ pairs N, ((Ps.filter (· ∣ x.1 * x.2)).card : ℝ) * W x := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ pairs N, Real.log N / Real.log P * W x := by
        refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (hW x)
        obtain ⟨ha, hb, hab⟩ := mem_pairs hx
        have h1 : 1 ≤ x.1 * x.2 := Nat.one_le_iff_ne_zero.2 (by positivity)
        have h1' : (1 : ℝ) ≤ x.1 * x.2 := by exact_mod_cast h1
        rw [le_div_iff₀ hlogP]
        refine (card_primes_dvd_mul_log_le Ps hprime hP hpP h1).trans ?_
        push_cast
        exact Real.log_le_log (by linarith) hab
