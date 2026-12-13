-- Prove2me | solution 1 for ElliottHalberstam.LFunction_two_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:20:19.511771+00:00
-- url     : https://prove2.me/submissions/9234815c-405b-49da-bb87-74679d5f1782

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication
import Theorems.hex_f7.hex_37.Thm_ElliottHalberstam_one_le_re_LSeries_two

section
open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation

namespace ElliottHalberstam

variable {q1 q2 q3 : ℕ}

theorem LSeriesSummable_toArithmeticFunction {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable ↗(toArithmeticFunction (χ ·)) s :=
  (LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr
    (χ.LSeriesSummable_of_one_lt_re hs)

theorem LSeries_toArithmeticFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries ↗(toArithmeticFunction (χ ·)) s = LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

/-- `∑ (1 ⋆ χ)(n) n^{-s} = ζ(s) L(s, χ)`. -/
theorem LSeries_zetaMul {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries ↗(zetaMul χ) s = riemannZeta s * LFunction χ s := by
  have hz : LSeriesSummable ↗((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s :=
    LSeriesSummable_zeta_iff.mpr hs
  rw [zetaMul, ArithmeticFunction.LSeries_mul' hz (LSeriesSummable_toArithmeticFunction χ hs),
    LSeries_toArithmeticFunction χ hs]
  congr 1
  exact LSeries_zeta_eq_riemannZeta hs

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    0 < (LFunction χ 2).re := by
  have h2 : (1 : ℝ) < ((2 : ℂ)).re := by simp
  have h1 := one_le_re_LSeries_two (zetaMul χ) (zetaMul_nonneg hχ2)
    (isMultiplicative_zetaMul χ).map_one (fun s hs ↦ LSeriesSummable_zetaMul χ hs)
  rw [LSeries_zetaMul χ h2, Complex.mul_re] at h1
  have hz := riemannZeta_pos_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  rw [Complex.pos_iff] at hz
  have hz1 : 0 < (riemannZeta 2).re := by simpa using hz.1
  have hz2 : (riemannZeta 2).im = 0 := by simpa using hz.2.symm
  rw [hz2, zero_mul, sub_zero] at h1
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith
