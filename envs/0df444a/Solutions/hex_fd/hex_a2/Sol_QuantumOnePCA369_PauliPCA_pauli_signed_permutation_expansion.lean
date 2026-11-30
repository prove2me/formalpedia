-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pauli_signed_permutation_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:32.154871+00:00
-- url     : https://prove2.me/submissions/ca4311e6-2346-4813-82af-c20c937ac429

import Mathlib
import Theorems.hex_f8.hex_99.Thm_QuantumOnePCA369_PauliPCA_pauli_basis_action
open Matrix
namespace QuantumOnePCA369.PauliPCA.PEaux
open QuantumOnePCA369.PauliPCA
theorem pauli_expansion {n : ℕ} (x z : Bits n) :
    pauli x z = ∑ y : Bits n, (iPow (dot4 x z) * sgn (dot2 z y)) •
      vecMulVec (Pi.single (y + x) (1 : ℂ)) (Pi.single y (1 : ℂ)) := by
  ext a b
  have h := congrFun (pauli_basis_action x z b) a
  have hcol : (pauli x z *ᵥ Pi.single b 1) a = pauli x z a b := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol] at h
  rw [h, Matrix.sum_apply, Finset.sum_eq_single b]
  · simp [vecMulVec_apply, Pi.single_apply]
  · intro y _ hyb
    simp [vecMulVec_apply, Pi.single_apply, Ne.symm hyb]
  · intro hb; exact absurd (Finset.mem_univ b) hb
end QuantumOnePCA369.PauliPCA.PEaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (x z : Bits n), pauli x z = ∑ y : Bits n, (iPow (dot4 x z) * sgn (dot2 z y)) • vecMulVec (Pi.single (y + x) (1 : ℂ)) (Pi.single y (1 : ℂ)) := by
  intro n x z
  exact QuantumOnePCA369.PauliPCA.PEaux.pauli_expansion x z
