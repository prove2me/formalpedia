-- Prove2me | solution 1 for HodgeComputer.DiagonalPermutation.VanishJ3Mu000002C
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T04:16:07.450859+00:00
-- url     : https://prove2.me/submissions/b1be6c2e-22e8-482c-8ede-f5400ef03a85

import Theorems.hex_42.hex_af.Thm_HodgeComputer_DiagonalPermutation_VanishJ3Mu000002Zero
import Definitions.hex_21.hex_e6.Def_HodgeComputerDiagonalPermutationVanishJ3Mu000002Defs
import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

set_option autoImplicit false

set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.DiagonalPermutation.n

noncomputable section

open MvPolynomial PolynomialEncoding.KroneckerCheck
open VanishJ3Mu000002

-- ===================================================================
-- C BRIDGE: VanishJ3Mu000002Zero (Z) -> VanishJ3Mu000002C (C).
-- Map lemmas: each Z poly maps to its C expr times the scale.
-- ===================================================================




lemma hmap_Lz : MvPolynomial.map (algebraMap ℤ ℂ) Lz =
    MvPolynomial.C (1002001 : ℂ) * Lexpr := by
  simp only [Lz, Lzg0, Lzg1, Lzg2, Lzg3, Lzg4, Lzg5, Lzc0, Lzc1, Lzc2, Lzc3, Lzc4, Lzc5, Lzc6, Lzc7, Lzc8, Lzc9, Lzc10, Lzc11, Lzc12, Lzc13, Lzc14, Lzc15, Lzc16, Lzc17, Lzc18, Lzc19, Lzc20, Lzc21, Lzc22, Lzc23, Lzc24, Lzc25, Lzc26, Lzc27, Lzc28, Lzc29, Lzc30, Lzc31, Lzc32, Lzc33, Lzc34, Lzc35, Lzc36, Lzc37, Lzc38, Lzc39, Lzc40, Lzc41, Lzc42, Lzc43, Lexpr, Lexpr_c0, Lexpr_c1, Lexpr_c2, Lexpr_c3, Lexpr_c4, Lexpr_c5, map_add, map_sub, map_mul, map_pow, map_zero, map_one, MvPolynomial.map_C, MvPolynomial.map_X] <;> (try simp only [← MvPolynomial.C_mul, mul_add, add_mul, ← mul_assoc]) <;> (try simp only [map_ofNat, map_neg, map_one]) <;> (try norm_num) <;> (try simp only [map_ofNat, map_neg, map_one]) <;> ring

lemma C_div7_5005 : MvPolynomial.C ((1:ℂ)/7) * (5005 : MvPolynomial (Fin 6) ℂ) = 715 := by
  rw [show (5005 : MvPolynomial (Fin 6) ℂ) = MvPolynomial.C (5005:ℂ) from (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 5005).symm]
  rw [← MvPolynomial.C_mul]
  have h : ((1:ℂ)/7) * (5005:ℂ) = (715:ℂ) := by norm_num
  rw [h]
  exact (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 715)

lemma C_div13_5005 : MvPolynomial.C ((1:ℂ)/13) * (5005 : MvPolynomial (Fin 6) ℂ) = 385 := by
  rw [show (5005 : MvPolynomial (Fin 6) ℂ) = MvPolynomial.C (5005:ℂ) from (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 5005).symm]
  rw [← MvPolynomial.C_mul]
  have h : ((1:ℂ)/13) * (5005:ℂ) = (385:ℂ) := by norm_num
  rw [h]
  exact (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 385)

lemma C_div11_5005 : MvPolynomial.C ((1:ℂ)/11) * (5005 : MvPolynomial (Fin 6) ℂ) = 455 := by
  rw [show (5005 : MvPolynomial (Fin 6) ℂ) = MvPolynomial.C (5005:ℂ) from (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 5005).symm]
  rw [← MvPolynomial.C_mul]
  have h : ((1:ℂ)/11) * (5005:ℂ) = (455:ℂ) := by norm_num
  rw [h]
  exact (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 6) ℂ) 455)

-- The hmap_Fz goal, after the expansion phases, carries the RHS coefficients
-- in the form `5005 * (m * C (1/k))` (5005 leftmost, C innermost) -- the
-- plain C_div lemmas (`C (1/k) * 5005`) never match that nesting. These
-- helpers match the actual nesting.
-- The hmap_Fz goal, after ring_nf, is left-nested with coefficients last:
-- `(m * C (1/k)) * 5005`. These helpers match that exact nesting (the earlier
-- right-nested `5005 * (p * C (1/k))` form never occurs).
lemma mul_C_div7_5005 (m : MvPolynomial (Fin 6) ℂ) :
    (m * MvPolynomial.C ((1:ℂ)/7)) * (5005 : MvPolynomial (Fin 6) ℂ) = m * 715 := by
  rw [mul_assoc, C_div7_5005]

lemma mul_C_div11_5005 (m : MvPolynomial (Fin 6) ℂ) :
    (m * MvPolynomial.C ((1:ℂ)/11)) * (5005 : MvPolynomial (Fin 6) ℂ) = m * 455 := by
  rw [mul_assoc, C_div11_5005]

lemma mul_C_div13_5005 (m : MvPolynomial (Fin 6) ℂ) :
    (m * MvPolynomial.C ((1:ℂ)/13)) * (5005 : MvPolynomial (Fin 6) ℂ) = m * 385 := by
  rw [mul_assoc, C_div13_5005]

lemma hmap_Fz : MvPolynomial.map (algebraMap ℤ ℂ) Fz =
    MvPolynomial.C (1001 : ℂ) * HodgeComputer.DiagonalPermutation.F := by
  simp only [Fz, Fzg0, Fzg1, Fzc0, Fzc1, Fzc2, Fzc3, Fzc4, Fzc5, Fzc6, Fzc7, Fzc8, Fzc9, Fzc10, Fzc11, HodgeComputer.DiagonalPermutation.F, map_add, map_sub, map_mul, map_pow, map_zero, map_one, MvPolynomial.map_C, MvPolynomial.map_X] <;> (try simp only [← MvPolynomial.C_mul, mul_add, add_mul, ← mul_assoc]) <;> (try simp only [map_ofNat, map_neg, map_one]) <;> (try norm_num) <;> (try simp only [map_ofNat, map_neg, map_one]) <;> (simp only [mul_assoc, C_div7_5005, C_div13_5005, C_div11_5005] <;> simp) <;> ring_nf
  (repeat rw [mul_C_div7_5005])
  (repeat rw [mul_C_div11_5005])
  (repeat rw [mul_C_div13_5005])

lemma hmap_qz : MvPolynomial.map (algebraMap ℤ ℂ) qz =
    MvPolynomial.C (1001 : ℂ) * qexpr := by
  simp only [qz, qzg0, qzc0, qzc1, qzc2, qexpr, map_add, map_sub, map_mul, map_pow, map_zero, map_one, MvPolynomial.map_C, MvPolynomial.map_X] <;> (try simp only [← MvPolynomial.C_mul, mul_add, add_mul, ← mul_assoc]) <;> (try simp only [map_ofNat, map_neg, map_one]) <;> (try norm_num) <;> (try simp only [map_ofNat, map_neg, map_one]) <;> ring

lemma hmap_rz : MvPolynomial.map (algebraMap ℤ ℂ) rz =
    MvPolynomial.C (1002001 : ℂ) * rexpr := by
  simp only [rz, rzg0, rzg1, rzg2, rzg3, rzg4, rzg5, rzg6, rzg7, rzg8, rzg9, rzc0, rzc1, rzc2, rzc3, rzc4, rzc5, rzc6, rzc7, rzc8, rzc9, rzc10, rzc11, rzc12, rzc13, rzc14, rzc15, rzc16, rzc17, rzc18, rzc19, rzc20, rzc21, rzc22, rzc23, rzc24, rzc25, rzc26, rzc27, rzc28, rzc29, rzc30, rzc31, rzc32, rzc33, rzc34, rzc35, rzc36, rzc37, rzc38, rzc39, rzc40, rzc41, rzc42, rzc43, rzc44, rzc45, rzc46, rzc47, rzc48, rzc49, rzc50, rzc51, rzc52, rzc53, rzc54, rzc55, rzc56, rzc57, rzc58, rzc59, rzc60, rzc61, rzc62, rzc63, rzc64, rzc65, rzc66, rzc67, rzc68, rzc69, rzc70, rzc71, rzc72, rexpr, rexpr_c0, rexpr_c1, rexpr_c2, rexpr_c3, rexpr_c4, rexpr_c5, rexpr_c6, rexpr_c7, rexpr_c8, rexpr_c9, map_add, map_sub, map_mul, map_pow, map_zero, map_one, MvPolynomial.map_C, MvPolynomial.map_X] <;> (try simp only [← MvPolynomial.C_mul, mul_add, add_mul, ← mul_assoc]) <;> (try simp only [map_ofNat, map_neg, map_one]) <;> (try norm_num) <;> (try simp only [map_ofNat, map_neg, map_one]) <;> ring

theorem solution : Lexpr =
    HodgeComputer.DiagonalPermutation.F * qexpr + rexpr := by
  have h := congrArg (MvPolynomial.map (algebraMap ℤ ℂ)) HodgeComputer.DiagonalPermutation.VanishJ3Mu000002Zero
  simp only [V000002, hmap_Lz, hmap_Fz, hmap_qz, hmap_rz, map_add, map_sub, map_mul, map_pow, map_zero, map_one, MvPolynomial.map_C, MvPolynomial.map_X, map_ofNat, ← MvPolynomial.C_mul, mul_add, add_mul, ← mul_assoc] at h
  have h2 : (1002001 : MvPolynomial (Fin 6) ℂ) * (Lexpr -
      (HodgeComputer.DiagonalPermutation.F * qexpr + rexpr)) = 0 := by
    linear_combination h
  have hC : (1002001 : MvPolynomial (Fin 6) ℂ) ≠ 0 := by
    norm_num
  have hQ := (mul_eq_zero.mp h2).resolve_left hC
  exact sub_eq_zero.mp hQ
