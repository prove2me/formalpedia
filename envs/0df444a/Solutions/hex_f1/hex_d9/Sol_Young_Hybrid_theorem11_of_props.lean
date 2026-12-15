-- Prove2me | solution 1 for Young.Hybrid.theorem11_of_props
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:50:16.898264+00:00
-- url     : https://prove2.me/submissions/6a8c0e80-0b24-497e-b403-af6792c2aedd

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
import Theorems.hex_d1.hex_20.Thm_Young_Hybrid_h2_two
import Theorems.hex_de.hex_45.Thm_Young_Hybrid_theorem11_of_h1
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







/-- The exponents `e_n = 1 + 1/(n+1)`, with `2 - 1/e_n = e_{n+1}`. -/
theorem two_sub_inv_exp (n : ℕ) : 2 - 1 / (1 + 1 / ((n : ℝ) + 1)) = 1 + 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
  push_cast
  field_simp
  ring



end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- **The bootstrap**: Propositions 2.5 and 2.6, iterated from `H2(2)`, give Theorem 1.1. -/
theorem solution
    (P25 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H1 allΘ e → H2 allΘ (2 - 1 / e))
    (P26 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H2 allΘ e → H1 allΘ (2 - 1 / e)) : Theorem11 := by
  set ex : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1) with hex
  have hex1 : ∀ n, 1 ≤ ex n := fun n ↦ by
    simp only [hex]
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hex2 : ∀ n, ex n ≤ 2 := fun n ↦ by
    simp only [hex]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hstep : ∀ n, 2 - 1 / ex n = ex (n + 1) := fun n ↦ two_sub_inv_exp n
  have hH2 : ∀ n, H2 allΘ (ex (2 * n)) := by
    intro n
    induction n with
    | zero =>
      have : ex (2 * 0) = 2 := by simp only [hex]; norm_num
      rw [this]; exact h2_two
    | succ n ih =>
      have h1 := P26 _ (hex1 _) (hex2 _) ih
      rw [hstep] at h1
      have h2 := P25 _ (hex1 _) (hex2 _) h1
      rw [hstep] at h2
      simpa [show 2 * (n + 1) = 2 * n + 1 + 1 by ring] using h2
  refine theorem11_of_h1 fun δ hδ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨ex (2 * n + 1), hex1 _, ?_, by rw [← hstep]; exact P26 _ (hex1 _) (hex2 _) (hH2 n)⟩
  simp only [hex]
  have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) + 1 := by positivity
  have : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) ≤ δ := by
    rw [div_le_iff₀ hpos]
    rw [div_lt_iff₀ hδ] at hn
    push_cast
    nlinarith
  linarith
