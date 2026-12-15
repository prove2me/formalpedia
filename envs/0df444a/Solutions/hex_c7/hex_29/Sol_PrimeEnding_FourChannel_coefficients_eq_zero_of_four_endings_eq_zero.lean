-- Prove2me | solution 1 for PrimeEnding.FourChannel.coefficients_eq_zero_of_four_endings_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T12:10:47.4639+00:00
-- url     : https://prove2.me/submissions/33d63e5e-acd4-45f2-836b-367a8d44c5cf

import Mathlib

/- Alexander Richard Towell (queelius), with OpenAI Codex.
   Coefficient recovery for the channels in Meshaal Alenezi's FourChannel.lean.
   The public attempts by Meshaal Alenezi and garyholm use character
   orthogonality. Here a four-cycle gives the row identity directly.
   Adapted channel convention from the Prove2Me statement (Apache-2.0). -/
open DirichletCharacter
noncomputable section

namespace DecimalCycle
abbrev C := DirichletCharacter ℂ 10

def residual (v : C → ℂ) (u : (ZMod 10)ˣ) : ℂ :=
  -(1 / 4) * ∑ χ, χ (u : ZMod 10)⁻¹ * v χ

def e1 : (ZMod 10)ˣ := ZMod.unitOfCoprime 1 (by norm_num)
def e3 : (ZMod 10)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
def e7 : (ZMod 10)ˣ := ZMod.unitOfCoprime 7 (by norm_num)
def e9 : (ZMod 10)ˣ := ZMod.unitOfCoprime 9 (by norm_num)

private lemma generator (ψ : C) (h : ψ 3 = 1) : ψ = 1 := by
  have h9 : ψ 9 = 1 := by
    rw [show (9 : ZMod 10) = 3 * 3 by decide, map_mul, h, one_mul]
  have h7 : ψ 7 = 1 := by
    rw [show (7 : ZMod 10) = 3 * 9 by decide, map_mul, h, h9, one_mul]
  ext u
  rw [MulChar.one_apply u.isUnit]
  have cases10 : ∀ t : (ZMod 10)ˣ, (t : ZMod 10) = 1 ∨
      (t : ZMod 10) = 3 ∨ (t : ZMod 10) = 7 ∨ (t : ZMod 10) = 9 := by decide
  rcases cases10 u with hu | hu | hu | hu
  · rw [hu, map_one]
  · rw [hu, h]
  · rw [hu, h7]
  · rw [hu, h9]

private lemma cycle_sum (ψ : C) [Decidable (ψ = 1)] :
    ψ 1 + ψ 3 + ψ 7 + ψ 9 = if ψ = 1 then 4 else 0 := by
  split
  next h =>
    subst ψ
    change (1 : C) e1 + (1 : C) e3 + (1 : C) e7 + (1 : C) e9 = 4
    rw [MulChar.one_apply e1.isUnit, MulChar.one_apply e3.isUnit,
        MulChar.one_apply e7.isUnit, MulChar.one_apply e9.isUnit]
    norm_num
  next h =>
    have rotate : ψ 3 * (ψ 1 + ψ 3 + ψ 7 + ψ 9) = ψ 1 + ψ 3 + ψ 7 + ψ 9 := by
      simp only [mul_add, ← map_mul, mul_one, show (3 : ZMod 10) * 3 = 9 by decide,
        show (3 : ZMod 10) * 7 = 1 by decide, show (3 : ZMod 10) * 9 = 7 by decide]
      ring
    exact (mul_eq_zero.mp (show (ψ 3 - 1) * (ψ 1 + ψ 3 + ψ 7 + ψ 9) = 0 by
      rw [sub_mul, rotate, one_mul, sub_self])).resolve_left
        (sub_ne_zero.mpr (fun h3 => h (generator ψ h3)))

private lemma row (κ χ : C) [Decidable (κ = χ)] :
    (κ * χ⁻¹) e1 + (κ * χ⁻¹) e3 + (κ * χ⁻¹) e7 + (κ * χ⁻¹) e9 =
      if κ = χ then 4 else 0 := by
  classical
  change (κ * χ⁻¹) 1 + (κ * χ⁻¹) 3 + (κ * χ⁻¹) 7 + (κ * χ⁻¹) 9 = _
  rw [cycle_sum]
  simp only [mul_inv_eq_one]

lemma recover (v : C → ℂ) (κ : C) :
    κ e1 * residual v e1 + κ e3 * residual v e3 +
      κ e7 * residual v e7 + κ e9 * residual v e9 = -v κ := by
  classical
  have expand (u : (ZMod 10)ˣ) : κ u * residual v u =
      ∑ χ : C, (κ * χ⁻¹) u * (-(1 / 4) * v χ) := by
    unfold residual
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [MulChar.mul_apply, MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    ring
  simp only [expand, ← Finset.sum_add_distrib, ← add_mul, row]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring
end DecimalCycle
open DecimalCycle

theorem solution (v : C → ℂ) (h1 : residual v e1 = 0)
    (h3 : residual v e3 = 0) (h7 : residual v e7 = 0)
    (h9 : residual v e9 = 0) (κ : C) : v κ = 0 := by
  have h := (recover v κ).symm
  simpa only [h1, h3, h7, h9, mul_zero, add_zero, neg_eq_zero] using h

end
