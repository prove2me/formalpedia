-- Prove2me | solution 1 for PiNormality.TaylorDenominator.product_coeff_integral
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T09:45:34.99348+00:00
-- url     : https://prove2.me/submissions/d4f08095-ea59-4704-a7c1-6ea37e970252

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_2d.hex_6a.Thm_PiNormality_TaylorDenominator_cleared_log_integral

open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.TaylorDenominator
open PiNormality.TaylorDenominator
theorem solution {m : ℕ} (T e d : Fin m → ℕ)
    (hd : ∀ i, d i ≤ e i) (k : ℕ) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      (∏ i, PowerSeries.trunc (T i) (PowerSeries.log ℂ) ^ d i).coeff k ∈
      (Int.castRingHom ℂ).range := by
  let φ := Int.castRingHom ℂ
  let S := (Polynomial.mapRingHom φ).range
  let L (i : Fin m) := Nat.lcmUpto (T i - 1)
  let f (i : Fin m) := PowerSeries.trunc (T i) (PowerSeries.log ℂ)
  have hi (i : Fin m) : Polynomial.C ((L i : ℂ) ^ e i) * f i ^ d i ∈ S := by
    have hL : Polynomial.C (L i : ℂ) ∈ S := ⟨Polynomial.C (L i : ℤ), by simp [φ]⟩
    have h := S.mul_mem (S.pow_mem hL (e i - d i)) (S.pow_mem (cleared_log_integral (T i)) (d i))
    change Polynomial.C ((L i : ℂ) ^ e i) * f i ^ d i ∈ S
    rw [show e i = (e i - d i) + d i from (Nat.sub_add_cancel (hd i)).symm, pow_add]
    simpa only [map_mul, map_pow, mul_pow, mul_assoc, L, f] using h
  have hprod := S.prod_mem (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [Finset.prod_mul_distrib, ← map_prod] at hprod
  exact (by simpa only [Polynomial.coeff_C_mul] using
    (Polynomial.mem_map_range φ).mp hprod k)
