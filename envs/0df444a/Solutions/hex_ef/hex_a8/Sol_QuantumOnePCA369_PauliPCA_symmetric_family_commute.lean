-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.symmetric_family_commute
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:43:34.346016+00:00
-- url     : https://prove2.me/submissions/e8887c20-23b1-4751-925d-c83abfe7d1ee

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_fd.hex_a7.Thm_QuantumOnePCA369_PauliPCA_pauli_commutation
open Matrix
namespace QuantumOnePCA369.PauliPCA.GPaux
open QuantumOnePCA369.PauliPCA
lemma symp_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : A.IsSymm) (x x' : Bits n) :
    dot2 (A *ᵥ x) x' + dot2 (A *ᵥ x') x = 0 := by
  have h : dot2 (A *ᵥ x') x = dot2 (A *ᵥ x) x' := by
    unfold dot2
    simp only [mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.apply i j]; ring
  rw [h]; exact CharTwo.add_self_eq_zero _
theorem family_commute {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : A.IsSymm) (x x' : Bits n) :
    pauli x (A *ᵥ x) * pauli x' (A *ᵥ x') = pauli x' (A *ᵥ x') * pauli x (A *ᵥ x) := by
  rw [pauli_commutation, symp_zero A hA x x']
  simp [sgn]
end QuantumOnePCA369.PauliPCA.GPaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)), A.IsSymm → ∀ (x x' : Bits n), pauli x (A *ᵥ x) * pauli x' (A *ᵥ x') = pauli x' (A *ᵥ x') * pauli x (A *ᵥ x) := by
  intro n A hA x x1
  exact QuantumOnePCA369.PauliPCA.GPaux.family_commute A hA x x1
