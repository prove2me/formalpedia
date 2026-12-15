-- Prove2me | solution 1 for Young.Hybrid.youngSum_le_all
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:41.223243+00:00
-- url     : https://prove2.me/submissions/fdd866ba-d3c8-473f-aa49-df80cb16e4b6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_76.hex_c8.Thm_Young_Hybrid_continuous_lamTheta
import Mathlib

/-!
# Young's trivial bound (1.5)

`Δ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)` (`trivial_bound`).

Split the pairs `(a, b)` according to `b ≤ √N` or `b > √N` (then `a < √N`). In the first part,
`∑_{a,b} α_{a,b} λ(a, b) = ∑_{b ≤ √N} \bar{ψ(b)} b^{−it} ∑_{a ≤ N/b} α_{a,b} ψ(a) a^{it}`; Cauchy–Schwarz
with weights `1/b`, `b` and the hybrid large sieve (`hybridLargeSieve`) for each inner sum, of
length `N/b`, give `(∑_{b ≤ √N} 1/b) ∑_b b (Q²kT + N/b) ∑_a |α_{a,b}|²`. The second part is the same
with `a` and `b` exchanged (and `α` conjugated).
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {Q k : ℕ}













/-! ### The pointwise split -/





















/-! ### The trivial bound -/





open scoped Classical in
theorem norm_sum_lamΘ_le (Θ : ThetaSel) {q k : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (t N : ℝ) (α : ℕ × ℕ → ℂ) :
    ‖∑ p ∈ pairs N, α p * lamΘ Θ χ θ t p‖ ^ 2 ≤ ‖∑ p ∈ pairs N, α p * lam χ θ t p‖ ^ 2 := by
  unfold lamΘ
  split_ifs
  · exact le_rfl
  · simp







end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

open scoped Classical in
/-- `Δ_Θ ≤ Δ`. -/
theorem solution (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    youngSum Θ Q k T N α ≤ youngSumAll Q k T N α := by
  unfold youngSum youngSumAll
  refine setIntegral_mono_on ?_ ?_ ?_ fun t _ ↦ ?_
  · refine (Continuous.integrableOn_Icc (a := -|T|) (b := |T|) ?_).mono_set ?_
    · refine continuous_finsetSum _ fun q _ ↦ continuous_finsetSum _ fun χ _ ↦
        continuous_finsetSum _ fun θ _ ↦ ((continuous_finsetSum _ fun p _ ↦
          continuous_const.mul (continuous_lamTheta Θ χ θ p)).norm.pow 2)
    · intro t ht
      simp only [dyadic, Set.mem_ofPred_eq] at ht
      exact abs_le.1 (ht.2.trans (le_abs_self T))
  · refine (Continuous.integrableOn_Icc (a := -|T|) (b := |T|) ?_).mono_set ?_
    · unfold lam; fun_prop
    · intro t ht
      simp only [dyadic, Set.mem_ofPred_eq] at ht
      exact abs_le.1 (ht.2.trans (le_abs_self T))
  · exact measurableSet_le measurable_const continuous_abs.measurable |>.inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  · exact sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ sum_le_sum fun θ _ ↦
      norm_sum_lamΘ_le Θ χ θ t N α
