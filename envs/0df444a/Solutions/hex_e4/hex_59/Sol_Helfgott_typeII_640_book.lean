-- Prove2me | solution 1 for Helfgott.typeII_640_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T02:55:43.380508+00:00
-- url     : https://prove2.me/submissions/eff7350a-580d-43e9-a4cc-0a374de2571e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_5c.hex_81.Def_V2T34_TIIDefs3
import Theorems.hex_c1.hex_77.Thm_Helfgott_typeII_gen_book
import Theorems.hex_a3.hex_bd.Thm_Helfgott_S2_le_640_book

set_option maxHeartbeats 4000000

open Real Finset MeasureTheory
open TernaryGoldbach.MinorArcs
open Helfgott

theorem solution {α x δ Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (h2α : 2 * α = a / q + δ / x + k) (hδQ : |δ / x| ≤ 1 / (q * Q)) (hδ8 : 8 ≤ |δ|) (hx : 0 < x)
    (hQx : x ≤ Q ^ 2) {U V : ℕ} (hU : 1 ≤ U) (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U)
    (hcV : |δ| * q * (1 + x / (2 * U * Q)) / 4 * rexp 1 ≤ V) :
    let c := |δ| * q * (1 + x / (2 * U * Q)) / 4
    ‖typeIIbook α x U V‖ ≤
      2 * x / √(|δ| * Nat.totient q) * √((Real.log (x / (U * V)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))) *
        (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * zeta3 * √(x / V) / U)) +
      4 * √(kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by

  intro c
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hQ0 : 0 < Q := by
    by_contra hQ; push Not at hQ
    have hq0 : (0 : ℝ) < q := by linarith
    have : 1 / (q * Q) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one
      (mul_nonpos_of_nonneg_of_nonpos hq0.le hQ)
    have : |δ / x| ≤ 0 := hδQ.trans this
    rw [abs_div, abs_of_pos hx] at this
    have : 0 < |δ| / x := div_pos (by linarith) hx
    linarith
  have hc1 : 1 ≤ c := by
    have h0 : 0 ≤ x / (2 * U * Q) := by positivity
    have : 8 * 1 * 1 ≤ |δ| * q * (1 + x / (2 * U * Q)) :=
      mul_le_mul (mul_le_mul hδ8 hq1 zero_le_one (by linarith)) (by linarith) zero_le_one
        (by positivity)
    simp only [c]; linarith
  have hδp : 0 < |δ| := by linarith
  have hm : 0 < 2 / |δ| := by positivity
  have h := typeII_gen_book (α := α) hq hx hU hV hVU hc1 hm hcV (fun W hW =>
    S2_le_640_book hq hcop h2α hδQ hδ8 hx hQx hU le_rfl hcV hW)
  refine h.trans (le_of_eq ?_)
  congr 2
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have e1 : √(2 / |δ| / (2 * Nat.totient q)) = 1 / √(|δ| * Nat.totient q) := by
    rw [show 2 / |δ| / (2 * Nat.totient q) = 1 / (|δ| * Nat.totient q) by field_simp,
      Real.sqrt_div' _ (by positivity), Real.sqrt_one]
  rw [e1]
  set A := Real.log (x / (U * V)) + Real.log c *
    (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))
  set B := 0.15107 * Real.log (x / (U * V)) + 0.0231 + 2 * zeta3 * √(x / V) / U
  rw [show A * (0.60428 * Real.log (x / (U * V)) + 0.0924 + 8 * zeta3 * √(x / V) / U) = 2 ^ 2 * (A * B) by
    simp only [B]; ring, Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num) (A * B),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring
