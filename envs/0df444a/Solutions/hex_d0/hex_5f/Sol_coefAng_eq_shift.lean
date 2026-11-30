-- Prove2me | solution 1 for coefAng_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:46.483581+00:00
-- url     : https://prove2.me/submissions/45c9609a-e291-40ee-8801-07ab420fb9e9

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
variable (F : ℂ → ℂ) (k : ℝ)
theorem _root_.solution (r θ : ℝ) :
    coefAng F k r θ = (-(I * k / 2) * dAng F r θ) • shiftAdj +
      (-(I * k / 2) * conj (dAng F r θ)) • shift := by
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℝ, dAng F r θ = p + q * I := ⟨_, _, (Complex.re_add_im _).symm⟩
  rw [coefAng, opX, opY, hpq]
  have h1 : ((p : ℂ) + q * I).re = p := by simp
  have h2 : ((p : ℂ) + q * I).im = q := by simp
  have h3 : conj ((p : ℂ) + q * I) = p - q * I := by
    apply Complex.ext <;> simp
  rw [h1, h2, h3]
  ext x n
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring
