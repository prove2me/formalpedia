-- Prove2me | solution 1 for CityMoE.moe_tight
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:30:46.999488+00:00
-- url     : https://prove2.me/submissions/0b0adfc0-3694-408c-84e6-c0873a562c69

import Mathlib
import Definitions.hex_13.hex_9f.Def_CityMoE

namespace CityMoE

open scoped BigOperators Matrix ComplexOrder

namespace TightAux

lemma sum_reg1 {α : Type*} [AddCommMonoid α] (f : Reg 1 → α) :
    ∑ x, f x = f (fun _ => false) + f (fun _ => true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  rfl

/-- amplitude vector `a|0⟩ + b|1⟩` on `Reg 1 × Unit × Unit` -/
noncomputable def w (a b : ℝ) : Reg 1 × Unit × Unit → ℂ :=
  fun p => if p.1 0 then (b : ℂ) else (a : ℂ)

noncomputable def strat (a b : ℝ) : Strategy 1 where
  B := Unit
  C := Unit
  ρ := Matrix.vecMulVec (w a b) (star (w a b))
  Bm := fun _ x => if x = (fun _ => false) then 1 else 0
  Cm := fun _ x => if x = (fun _ => false) then 1 else 0

lemma ne_tf : ¬ ((fun _ => true : Reg 1) = fun _ => false) := by
  intro h; simpa using congrFun h 0

lemma povm : IsPOVM (fun x : Reg 1 => if x = (fun _ => false) then (1 : Matrix Unit Unit ℂ) else 0) := by
  refine ⟨fun o => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  · rw [sum_reg1]; simp [ne_tf]

lemma htr (a b : ℝ) (hcs : a ^ 2 + b ^ 2 = 1) :
    (Matrix.vecMulVec (w a b) (star (w a b))).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
    sum_reg1, w, Pi.star_apply]
  simp
  norm_cast
  linarith

lemma hwin (a b : ℝ) (hc2 : a ^ 2 = 1 / 2 + Real.sqrt 2 / 4) (hcs : a ^ 2 + b ^ 2 = 1)
    (hsc : b * a = Real.sqrt 2 / 4) :
    ((2 : ℝ) ^ 1)⁻¹ * ∑ θ : Reg 1, ((winOp θ
      (fun x : Reg 1 => if x = (fun _ => false) then (1 : Matrix Unit Unit ℂ) else 0)
      (fun x : Reg 1 => if x = (fun _ => false) then (1 : Matrix Unit Unit ℂ) else 0) *
      Matrix.vecMulVec (w a b) (star (w a b))).trace).re = 1 / 2 + 1 / (2 * Real.sqrt 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [winOp, sum_reg1, ne_tf, if_true, if_false]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Fintype.sum_prod_type, sum_reg1, w, tens3, A, bb84, bb84Amp, Matrix.add_apply,
    Pi.star_apply]
  simp
  field_simp
  have h3 : (a + b) ^ 2 = 1 + Real.sqrt 2 / 2 := by nlinarith
  rw [h3, hc2, hs2]
  nlinarith [hs2]

end TightAux

open TightAux in
theorem moe_tight' :
    ∃ S : Strategy 1, S.IsValid ∧ S.winProb = 1 / 2 + 1 / (2 * Real.sqrt 2) := by
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / 8)
  have hc2 : Real.cos (Real.pi / 8) ^ 2 = 1 / 2 + Real.sqrt 2 / 4 := by
    rw [Real.cos_sq]
    have : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [this, Real.cos_pi_div_four]; ring
  have hsc : Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sqrt 2 / 4 := by
    have h := Real.sin_two_mul (Real.pi / 8)
    have : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [this, Real.sin_pi_div_four] at h
    linarith
  exact ⟨strat _ _, ⟨⟨Matrix.posSemidef_vecMulVec_self_star _, htr _ _ hcs⟩,
    fun _ => povm, fun _ => povm⟩, hwin _ _ hc2 hcs hsc⟩

end CityMoE

open CityMoE in
theorem solution :
    ∃ S : Strategy 1, S.IsValid ∧ S.winProb = 1 / 2 + 1 / (2 * Real.sqrt 2) :=
  CityMoE.moe_tight'
