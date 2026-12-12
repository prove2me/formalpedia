-- Prove2me | solution 1 for SymBoolFunc.rationalCoeff_geomTail
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:55.691571+00:00
-- url     : https://prove2.me/submissions/8aedaa59-5958-4c1e-bd07-48574b857141

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails

section

namespace SymBoolFunc

open Polynomial Finset Metric
open scoped ComplexConjugate

theorem eval_descPochhammer_comp_sub_one (a : ℕ) (w : ℂ) :
    ((descPochhammer ℂ a).comp (X - 1)).eval w = (descPochhammer ℂ a).eval (w - 1) := by
  rw [eval_comp]; simp

theorem geomTailPoly_eval (m : ℕ) (q : ℝ) (w : ℂ) :
    (geomTailPoly m q).eval w = ∑ a ∈ range (m + 1),
      (-1 : ℂ) ^ a * (m.choose a : ℂ) * (q : ℂ) ^ (m - a) * (1 - (q : ℂ)) ^ a /
        (a.factorial : ℂ) * (descPochhammer ℂ a).eval (w - 1) := by
  simp only [geomTailPoly, eval_finsetSum, eval_mul, eval_C, eval_descPochhammer_comp_sub_one]

theorem geomTailPoly_eval_succ (m : ℕ) (q : ℝ) (i : ℕ) :
    (geomTailPoly m q).eval ((i + 1 : ℕ) : ℂ) = ∑ a ∈ range (m + 1),
      (-1 : ℂ) ^ a * (m.choose a : ℂ) * (q : ℂ) ^ (m - a) * (1 - (q : ℂ)) ^ a *
        (i.choose a : ℂ) := by
  rw [geomTailPoly_eval]
  refine sum_congr rfl fun a _ ↦ ?_
  have h1 : ((i + 1 : ℕ) : ℂ) - 1 = (i : ℂ) := by push_cast; ring
  rw [h1, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  push_cast
  field_simp

/-- `∑_i ψ_{m,q}(i+1) x^i = (q - x)^m/(1 - x)^{m+1}` as power series. -/
theorem rationalCoeff_geomTail__sol (m : ℕ) (q : ℝ) (i : ℕ) :
    rationalCoeff ((C (q : ℂ) - X) ^ m) ((1 - X) ^ (m + 1)) i =
      (geomTailPoly m q).eval ((i + 1 : ℕ) : ℂ) := by
  set g : ℂ := 1 - (q : ℂ) with hg
  set T : PowerSeries ℂ := ∑ a ∈ range (m + 1),
    PowerSeries.C ((m.choose a : ℂ) * (q : ℂ) ^ (m - a) * (-g) ^ a) *
      (PowerSeries.X ^ a * PowerSeries.mk (fun n ↦ (((a + n).choose a : ℕ) : ℂ))) with hT
  have hD : PowerSeries.constantCoeff (((1 - X) ^ (m + 1) : ℂ[X]) : PowerSeries ℂ) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero]; simp
  have hTD : T * (((1 - X) ^ (m + 1) : ℂ[X]) : PowerSeries ℂ) =
      (((C (q : ℂ) - X) ^ m : ℂ[X]) : PowerSeries ℂ) := by
    simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coe_C]
    have hsplit : ∀ a ∈ range (m + 1), (1 - PowerSeries.X : PowerSeries ℂ) ^ (m + 1) =
        (1 - PowerSeries.X) ^ (a + 1) * (1 - PowerSeries.X) ^ (m - a) := fun a ha ↦ by
      rw [← pow_add]; congr 1; have := mem_range.mp ha; omega
    have hmk : ∀ a : ℕ, PowerSeries.mk (fun n ↦ (((a + n).choose a : ℕ) : ℂ)) *
        (1 - PowerSeries.X) ^ (a + 1) = 1 := fun a ↦ by
      have := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S := ℂ) (d := a)
      simpa using this
    have hq : (PowerSeries.C (q : ℂ) - PowerSeries.X : PowerSeries ℂ) =
        PowerSeries.C (-g) * PowerSeries.X + PowerSeries.C (q : ℂ) * (1 - PowerSeries.X) := by
      simp only [hg, map_neg, map_sub, map_one]; ring
    rw [hq, add_pow, hT, sum_mul]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [hsplit a ha, mul_pow, mul_pow]
    calc PowerSeries.C ((m.choose a : ℂ) * (q : ℂ) ^ (m - a) * (-g) ^ a) *
          (PowerSeries.X ^ a * PowerSeries.mk (fun n ↦ (((a + n).choose a : ℕ) : ℂ))) *
          ((1 - PowerSeries.X) ^ (a + 1) * (1 - PowerSeries.X) ^ (m - a))
        = PowerSeries.C ((m.choose a : ℂ) * (q : ℂ) ^ (m - a) * (-g) ^ a) * PowerSeries.X ^ a *
            (1 - PowerSeries.X) ^ (m - a) *
            (PowerSeries.mk (fun n ↦ (((a + n).choose a : ℕ) : ℂ)) *
              (1 - PowerSeries.X) ^ (a + 1)) := by ring
      _ = _ := by
          rw [hmk, mul_one]
          simp only [map_mul, map_pow, map_natCast]
          ring
  have hinv : (((C (q : ℂ) - X) ^ m : ℂ[X]) : PowerSeries ℂ) *
      (((1 - X) ^ (m + 1) : ℂ[X]) : PowerSeries ℂ)⁻¹ = T :=
    ((PowerSeries.eq_mul_inv_iff_mul_eq hD).mpr hTD).symm
  rw [rationalCoeff, hinv, geomTailPoly_eval_succ, hT, map_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs with hai
  · rw [show a + (i - a) = i by omega, hg]
    rw [show (-(1 - (q : ℂ))) = (-1) * (1 - q) by ring, mul_pow]
    ring
  · rw [Nat.choose_eq_zero_of_lt (n := i) (k := a) (by omega)]; push_cast; ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.rationalCoeff_geomTail__sol := @SymBoolFunc.rationalCoeff_geomTail__sol
