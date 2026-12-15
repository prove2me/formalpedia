-- Prove2me | solution 1 for Young.Hybrid.theorem11_of_h1
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:06.221394+00:00
-- url     : https://prove2.me/submissions/231c3e2f-34d3-4ad1-b450-d01a3a8b7b32

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
import Mathlib

/-!
# The bootstrap of Section 2: Theorems 1.5 and 1.6 imply Theorem 1.1

`H1 e`: `Δ ≪ X^ε (Q²kT + N^e)` and `H2 e`: `Δ ≪ X^ε ((Q²kT)^e + N)`, with `X = QkTN`.
The trivial bound gives `H2 2` (`h2_two`).  Young's Proposition 2.6 (`h1_of_h2`) and
Proposition 2.5 (`h2_of_h1`) improve `e` to `2 - 1/e`, and `H1 e` for `e` close to `1` gives
Theorem 1.1 (`theorem11_of_h1`).  This file: the setup, Lemmas 2.3 and 2.4, and the two ends of
the chain.
-/

open Finset Real

namespace Young.Hybrid



















/-! ### The two ends of the chain -/











end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- **`H1(e)` for `e` arbitrarily close to `1` gives Theorem 1.1.** -/
theorem solution (h : ∀ δ : ℝ, 0 < δ → ∃ e, 1 ≤ e ∧ e ≤ 1 + δ ∧ H1 allΘ e) : Theorem11 := by
  intro ε hε
  obtain ⟨e, he1, he2, he⟩ := h (ε / 2) (by positivity)
  obtain ⟨C, hC0, hC⟩ := he (ε / 2) (by positivity)
  refine ⟨C, fun Q T N k hQ hk hT hN ↦ youngBound_mono (hC Q T N k hQ hk hT hN) ?_⟩
  obtain ⟨hX1, -, -, -, hNX⟩ := le_prod_facts hQ hk hT hN
  set X := Q * k * T * N
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : 0 ≤ Q ^ 2 * k * T := by positivity
  have hXh : 1 ≤ X ^ (ε / 2) := Real.one_le_rpow hX1 (by positivity)
  have hNe : N ^ e ≤ N * X ^ (ε / 2) := by
    calc N ^ e ≤ N ^ (1 + ε / 2) := Real.rpow_le_rpow_of_exponent_le hN he2
      _ = N * N ^ (ε / 2) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
      _ ≤ N * X ^ (ε / 2) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) hNX (by positivity)) (by linarith)
  have hXX : X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have key : Q ^ 2 * k * T + N ^ e ≤ X ^ (ε / 2) * (Q ^ 2 * k * T + N) := by
    have : Q ^ 2 * k * T ≤ X ^ (ε / 2) * (Q ^ 2 * k * T) := le_mul_of_one_le_left hA hXh
    nlinarith
  calc C * X ^ (ε / 2) * (Q ^ 2 * k * T + N ^ e)
      ≤ C * X ^ (ε / 2) * (X ^ (ε / 2) * (Q ^ 2 * k * T + N)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = C * X ^ ε * (Q ^ 2 * k * T + N) := by rw [hXX]; ring
