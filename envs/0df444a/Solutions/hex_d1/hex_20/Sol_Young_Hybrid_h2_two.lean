-- Prove2me | solution 1 for Young.Hybrid.h2_two
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:49:13.6108+00:00
-- url     : https://prove2.me/submissions/684bd5d2-80a3-4876-a7e3-fa14e0c788c8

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
import Theorems.hex_43.hex_b1.Thm_Young_Hybrid_trivial_bound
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

theorem one_add_log_le {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    1 + log x ≤ (1 + 1 / ε) * x ^ ε := by
  have h1 : log x ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have h2 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have e : (1 + 1 / ε) * x ^ ε = x ^ ε + x ^ ε / ε := by ring
  linarith









end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- **The trivial bound gives `H2(2)`.** -/
theorem solution {Θ : ThetaSel} : H2 Θ 2 := by
  intro ε hε
  refine ⟨12400 * (1 + 1 / ε) ^ 2, by positivity, fun Q T N k hQ hk hT hN ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine youngBound_mono (trivial_bound hQ hk hT hN) ?_
  set A := Q ^ 2 * k * T
  set X := Q * k * T * N
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have hN1 := one_add_log_le hN hε
  have hT1 := one_add_log_le hT hε
  have hNT : N ^ ε * T ^ ε ≤ X ^ ε := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    refine Real.rpow_le_rpow (by positivity) ?_ hε.le
    have : N * T ≤ X := by
      have h1 : 1 ≤ Q * k := one_le_mul_of_one_le_of_one_le hQ hk'
      calc N * T = 1 * T * N := by ring
        _ ≤ Q * k * T * N := by gcongr
    exact this
  have hsq : A * √N ≤ (A ^ 2 + N) / 2 := by
    have h := sq_nonneg (A - √N)
    have := Real.sq_sqrt (show (0 : ℝ) ≤ N by linarith)
    nlinarith
  show _ ≤ _ * _ * ((Q ^ 2 * k * T) ^ (2 : ℝ) + N)
  rw [Real.rpow_two]
  have hlogs : (1 + log N) * (1 + log T) ≤ (1 + 1 / ε) ^ 2 * X ^ ε := by
    calc (1 + log N) * (1 + log T) ≤ ((1 + 1 / ε) * N ^ ε) * ((1 + 1 / ε) * T ^ ε) :=
          mul_le_mul hN1 hT1 (by linarith [Real.log_nonneg hT]) (by positivity)
      _ = (1 + 1 / ε) ^ 2 * (N ^ ε * T ^ ε) := by ring
      _ ≤ (1 + 1 / ε) ^ 2 * X ^ ε := mul_le_mul_of_nonneg_left hNT (by positivity)
  have hpos : 0 ≤ A * √N + N := by positivity
  calc 6200 * (1 + log N) * (1 + log T) * (A * √N + N)
      = 6200 * ((1 + log N) * (1 + log T)) * (A * √N + N) := by ring
    _ ≤ 6200 * ((1 + 1 / ε) ^ 2 * X ^ ε) * (A * √N + N) := by gcongr
    _ ≤ 6200 * ((1 + 1 / ε) ^ 2 * X ^ ε) * (2 * (A ^ 2 + N)) := by
        gcongr; nlinarith
    _ = 12400 * (1 + 1 / ε) ^ 2 * X ^ ε * (A ^ 2 + N) := by ring
