-- Prove2me | solution 1 for Young.Hybrid.h1_caseI
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:06.926569+00:00
-- url     : https://prove2.me/submissions/def433d0-6078-4b9f-9a5e-69ba69c4349a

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
import Theorems.hex_af.hex_46.Thm_Young_Hybrid_deltaPrimeBound_mono
import Theorems.hex_4f.hex_f6.Thm_Young_Hybrid_deltaPrime_of_h2
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
import Mathlib

/-!
# Young's Propositions 2.5 and 2.6

* `h1_of_h2` (Proposition 2.6): Theorem 1.6 and `H2(e)` give `H1(2 - 1/e)`.
* `h2_of_h1` (Proposition 2.5): Theorem 1.5 and `H1(e)` give `H2(2 - 1/e)`.

In each, the main case (`Q²kT ≥ N^{2-1/e}`, resp. `N ≥ (Q²kT)^{2-1/e}`) is the theorem with
`Δ̄'` bounded by Lemma 2.4 (resp. 2.3); the other case is reduced to it by pushing `Q`
(resp. `N`) up with Lemma 2.2 (resp. 2.1).
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

theorem pow_rpow_comm' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (η : ℝ) : (x ^ n) ^ η = (x ^ η) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
    mul_comm]

theorem rpow_le_sq_of_le {x y e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y) (he0 : 0 ≤ e)
    (he2 : e ≤ 2) : x ^ e ≤ y ^ 2 := by
  calc x ^ e ≤ y ^ e := Real.rpow_le_rpow hx hxy he0
    _ ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy he2
    _ = y ^ 2 := Real.rpow_two y

/-- `(V^n)^η ≤ V` when `nη ≤ 1` and `V ≥ 1`. -/
theorem pow_rpow_le_self {V η : ℝ} (hV : 1 ≤ V) (hη : 0 ≤ η) {n : ℕ} (hn : n * η ≤ 1) :
    (V ^ n) ^ η ≤ V := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  calc V ^ ((n : ℝ) * η) ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV hn
    _ = V := Real.rpow_one V

/-- `(x^{1/e})^e = x`. -/
theorem rpow_inv_rpow' {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) : (x ^ (1 / e)) ^ e = x := by
  rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ he.ne', Real.rpow_one]



/-! ### Proposition 2.6 -/







/-! ### Proposition 2.5 -/













end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- The main case of Proposition 2.6: `N² ≤ Q²kT N^{1/e}`, i.e. `N^{2-1/e} ≤ Q²kT`. -/
theorem solution (T16 : Theorem16' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H2 allΘ e) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
      N ^ 2 ≤ Q ^ 2 * k * T * N ^ (1 / e) →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * (Q ^ 2 * k * T)) := by
  intro ε hε
  set η := min (ε / 27) (1 / 30) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη27 : 27 * η ≤ ε := by have := min_le_left (ε / 27) (1 / 30); linarith
  have hη30 : 30 * η ≤ 1 := by have := min_le_right (ε / 27) (1 / 30); linarith
  obtain ⟨C16, hC16, hT16⟩ := T16 η hη
  obtain ⟨C2, hC2, hDP⟩ := deltaPrime_of_h2 he1 h hη
  refine ⟨C16 * (1 + 2 * C2), by positivity, fun Q T N k hQ hk hT hN hcase ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set A := Q ^ 2 * k * T with hAdef
  set X := Q * k * T * N with hXdef
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have he0 : 0 < e := by linarith
  have hNe : N ^ (1 / e) ≤ N := by
    calc N ^ (1 / e) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN (by rw [div_le_one he0]; exact he1)
      _ = N := Real.rpow_one N
  have hNA : N ≤ A := by nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ N by linarith) (1 / e)]
  -- the hypothesis of Theorem 1.6
  have hcond : N ≤ A := hNA
  set Qs := N / (k * Q * T) with hQs
  have hQs0 : 0 ≤ Qs := by positivity
  set W := (Qs ^ 2 * k * T * N) ^ η with hW
  have hW0 : 0 ≤ W := by positivity
  set V := X ^ η with hV
  have hV1 : 1 ≤ V := Real.one_le_rpow hX1 hη.le
  have hQsA : Qs ^ 2 * k * T = N ^ 2 / A := by
    rw [hQs, hAdef]; field_simp
  have hWV : W ≤ V ^ 3 := by
    rw [hW, hV, ← pow_rpow_comm' (by linarith)]
    refine Real.rpow_le_rpow (by positivity) ?_ hη.le
    rw [hQsA]
    have h1 : N ^ 2 / A * N ≤ N ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith [pow_pos (by linarith : (0:ℝ) < N) 3]
    exact h1.trans (pow_le_pow_left₀ (by linarith) hNX 3)
  set B := Qs ^ 2 * k * T * W ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  have hBeq : B = N ^ 2 / A * W ^ 3 := by rw [hB, hQsA]
  set Dw := C2 * (B ^ 3 * (N * W)) ^ η * (B ^ e + N * W) with hDw
  -- the window bound
  have hbar : DeltaPrimeBarBound η Qs k T N Dw := by
    intro R U M hR1 hR2 hU1 hU2 hM1 hM2
    refine deltaPrimeBound_mono (hDP R U M k (by linarith)) ?_
    have hRk : R ^ 2 * k * U ≤ B := by
      have hR : R ^ 2 ≤ (Qs * W) ^ 2 := pow_le_pow_left₀ (by linarith) hR2 2
      calc R ^ 2 * k * U ≤ (Qs * W) ^ 2 * k * (T * W) := by gcongr; linarith
        _ = B := by rw [hB]; ring
    have hRk0 : 0 ≤ R ^ 2 * k * U := by
      have : 0 ≤ U := by linarith
      positivity
    have hM0 : 0 ≤ M := by linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hRk0 hRk 3) hM2 hM0 (by positivity)) hη.le) hC2)
      (add_le_add (Real.rpow_le_rpow hRk0 hRk (by linarith)) hM2) (by positivity)
      (by positivity)
  have hY := hT16 Q T N k hQ hk hT hN hcond Dw (by positivity) hbar
  refine youngBound_mono hY ?_
  -- the arithmetic
  have hN2A : N ^ 2 / A ≤ N ^ (1 / e) := by
    rw [div_le_iff₀ (by linarith)]; linarith [mul_comm A (N ^ (1 / e))]
  have hBe : B ^ e ≤ N * V ^ 18 := by
    rw [hBeq, Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (N ^ 2 / A) ^ e ≤ N := by
      calc (N ^ 2 / A) ^ e ≤ (N ^ (1 / e)) ^ e :=
            Real.rpow_le_rpow (by positivity) hN2A (by linarith)
        _ = N := rpow_inv_rpow' (by linarith) he0
    have h2 : (W ^ 3) ^ e ≤ (V ^ 9) ^ 2 :=
      rpow_le_sq_of_le (by positivity) (by
        calc W ^ 3 ≤ (V ^ 3) ^ 3 := pow_le_pow_left₀ hW0 hWV 3
          _ = V ^ 9 := by ring) (one_le_pow₀ hV1) (by linarith) he2
    calc (N ^ 2 / A) ^ e * (W ^ 3) ^ e ≤ N * (V ^ 9) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = N * V ^ 18 := by ring
  have hBle : B ≤ N ^ 2 * V ^ 9 := by
    rw [hBeq]
    have h1 : N ^ 2 / A ≤ N ^ 2 := div_le_self (by positivity) hA
    calc N ^ 2 / A * W ^ 3 ≤ N ^ 2 * (V ^ 3) ^ 3 :=
          mul_le_mul h1 (pow_le_pow_left₀ hW0 hWV 3) (by positivity) (by positivity)
      _ = N ^ 2 * V ^ 9 := by ring
  have hpowη : (B ^ 3 * (N * W)) ^ η ≤ V ^ 8 := by
    have h1 : B ^ 3 * (N * W) ≤ X ^ 7 * V ^ 30 := by
      calc B ^ 3 * (N * W) ≤ (N ^ 2 * V ^ 9) ^ 3 * (N * V ^ 3) :=
            mul_le_mul (pow_le_pow_left₀ hB0 hBle 3) (mul_le_mul_of_nonneg_left hWV
              (by linarith)) (by positivity) (by positivity)
        _ = N ^ 7 * V ^ 30 := by ring
        _ ≤ X ^ 7 * V ^ 30 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by linarith) hNX 7) (by positivity)
    calc (B ^ 3 * (N * W)) ^ η ≤ (X ^ 7 * V ^ 30) ^ η :=
          Real.rpow_le_rpow (by positivity) h1 hη.le
      _ = (X ^ 7) ^ η * (V ^ 30) ^ η := Real.mul_rpow (by positivity) (by positivity)
      _ = V ^ 7 * (V ^ 30) ^ η := by rw [pow_rpow_comm' (by linarith)]
      _ ≤ V ^ 7 * V := mul_le_mul_of_nonneg_left
          (pow_rpow_le_self hV1 hη.le (by push_cast; linarith)) (by positivity)
      _ = V ^ 8 := by ring
  have hNW : N * W ≤ N * V ^ 18 := by
    refine mul_le_mul_of_nonneg_left (hWV.trans ?_) (by linarith)
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have hDw : A / N * Dw ≤ 2 * C2 * V ^ 26 * A := by
    have hAN : 0 ≤ A / N := by positivity
    have h1 : A / N * (B ^ e + N * W) ≤ 2 * A * V ^ 18 := by
      have := add_le_add hBe hNW
      calc A / N * (B ^ e + N * W) ≤ A / N * (N * V ^ 18 + N * V ^ 18) :=
            mul_le_mul_of_nonneg_left this hAN
        _ = 2 * A * V ^ 18 := by field_simp; ring
    calc A / N * Dw = C2 * (B ^ 3 * (N * W)) ^ η * (A / N * (B ^ e + N * W)) := by
          rw [hDw]; ring
      _ ≤ C2 * V ^ 8 * (2 * A * V ^ 18) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpowη hC2) h1 (by positivity) (by positivity)
      _ = 2 * C2 * V ^ 26 * A := by ring
  have hV27 : V ^ 27 ≤ X ^ ε := by
    rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  have hV26 : V * V ^ 26 = V ^ 27 := by ring
  calc C16 * X ^ η * (A + A / N * Dw) ≤ C16 * V * (A + 2 * C2 * V ^ 26 * A) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ C16 * V * (V ^ 26 * A + 2 * C2 * V ^ 26 * A) := by
        gcongr
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hV1)
    _ = C16 * (1 + 2 * C2) * V ^ 27 * A := by ring
    _ ≤ C16 * (1 + 2 * C2) * X ^ ε * A := by gcongr
