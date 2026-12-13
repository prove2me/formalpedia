-- Prove2me | solution 1 for ElliottHalberstam.LFunction_ofReal_im
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:22:08.024438+00:00
-- url     : https://prove2.me/submissions/3c53a831-dea1-4ad5-8cbd-b4a0a7d03559

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication
import Theorems.hex_10.hex_a9.Thm_ElliottHalberstam_LFunction_eq_stripSeries

section
open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem char_im_eq_zero {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (a : ZMod q) :
    (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 a with h | h | h <;> simp [h]

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ) : (LFunction χ σ).im = 0 := by
  have h := LFunction_eq_stripSeries (fun i ↦ χ i) (MulChar.sum_eq_zero_of_ne_one hχ)
    (fun i ↦ χ.norm_le_one i) (s := (σ : ℂ)) (by simpa using hσ)
  rw [show LFunction χ σ = ZMod.LFunction (fun i ↦ χ i) σ from rfl, h, stripSeries]
  have hterm : ∀ n : ℕ, periodicSum (fun i ↦ χ i) (n + 1) * cpowDiff (n + 1) (σ : ℂ)
      = (((periodicSum (fun i ↦ χ i) (n + 1) * cpowDiff (n + 1) (σ : ℂ)).re : ℝ) : ℂ) := by
    intro n
    refine Complex.ext (by simp) ?_
    have hp : (periodicSum (fun i ↦ χ i) (n + 1)).im = 0 := by
      rw [periodicSum, Complex.im_sum]
      exact Finset.sum_eq_zero fun m _ ↦ char_im_eq_zero hχ2 _
    have hc : ∀ m : ℕ, (((m : ℂ)) ^ (-(σ : ℂ))).im = 0 := by
      intro m
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg m)]
      exact Complex.ofReal_im _
    have hd : (cpowDiff (n + 1) (σ : ℂ)).im = 0 := by
      rw [cpowDiff, Complex.sub_im, hc, hc, sub_zero]
    rw [Complex.mul_im, hp, hd]; simp
  rw [tsum_congr hterm, ← Complex.ofReal_tsum]
  exact Complex.ofReal_im _
