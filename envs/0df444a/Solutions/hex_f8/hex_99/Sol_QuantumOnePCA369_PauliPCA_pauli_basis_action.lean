-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pauli_basis_action
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:38:15.5379+00:00
-- url     : https://prove2.me/submissions/6413a2a6-d8cb-4c7f-aded-d49e53c0b60e

import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
open Matrix
namespace QuantumOnePCA369.PauliPCA.P1aux
open QuantumOnePCA369.PauliPCA
theorem xz_entry (a b u v : ZMod 2) :
    pauliXZ a b u v = if u = v + a then sgn (b * v) else 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hsum : ∀ f : ZMod 2 → ℂ, ∑ w : ZMod 2, f w = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> rcases h2 u with rfl | rfl <;>
    rcases h2 v with rfl | rfl <;>
    simp [pauliXZ, pauliX, pauliZ, sgn, Matrix.mul_apply, Matrix.one_apply, hsum, h10, h01, h11,
      hv1, hv0]
theorem sgn_add' (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
    simp [sgn, h11, show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]
theorem prod_sgn {ι : Type*} (S : Finset ι) (c : ι → ZMod 2) :
    ∏ j ∈ S, sgn (c j) = sgn (∑ j ∈ S, c j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn, show (0 : ZMod 2).val = 0 from rfl]
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, sgn_add']
theorem pauli_basis_action {n : ℕ} (x z y : Bits n) :
    pauli x z *ᵥ Pi.single y 1 = (iPow (dot4 x z) * sgn (dot2 z y)) • Pi.single (y + x) 1 := by
  funext a
  have hcol : (pauli x z *ᵥ Pi.single y 1) a = pauli x z a y := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol]
  have ht : pauli x z a y = iPow (dot4 x z) * ∏ j, pauliXZ (x j) (z j) (a j) (y j) := rfl
  rw [ht]
  simp only [xz_entry, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.prod_ite_zero]
  by_cases h : a = y + x
  · have hall : ∀ j ∈ Finset.univ, a j = y j + x j := fun j _ => by rw [h]; rfl
    rw [if_pos hall, if_pos h, prod_sgn, mul_one]
    rfl
  · have hall : ¬ ∀ j ∈ Finset.univ, a j = y j + x j := by
      intro hh; exact h (funext fun j => hh j (Finset.mem_univ j))
    rw [if_neg hall, if_neg h, mul_zero, mul_zero]
end QuantumOnePCA369.PauliPCA.P1aux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (x z y : Bits n), (pauli x z) *ᵥ (Pi.single y 1) = (iPow (dot4 x z) * sgn (dot2 z y)) • Pi.single (y + x) 1 := by
  intro n x z y
  exact QuantumOnePCA369.PauliPCA.P1aux.pauli_basis_action x z y
