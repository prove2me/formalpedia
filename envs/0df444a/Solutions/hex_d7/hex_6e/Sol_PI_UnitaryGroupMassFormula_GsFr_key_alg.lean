-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.key_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:33.699274+00:00
-- url     : https://prove2.me/submissions/70630a00-a416-4c5d-af7a-e243319e4e57

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {U' Zt Z Vm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hU'adj : U' * U'.adjugate = 1)
    (hadj : Zt.adjugate = U'.adjugate * (Z.adjugate * Vmᴴ)) (hV : Vm ∈ C2.UTset (r + 1)) (c : Fin (r + 1)) :
    ∑ b, U' c b * Zt.adjugate b (Fin.last r) = Z.adjugate c (Fin.last r) := by
  have hV' : (∀ i j : Fin (r + 1), j < i → Vm i j = 0) ∧ ∀ i, Vm i i = 1 := hV
  obtain ⟨hV1, hV2⟩ := hV'
  have h1 : ∑ b, U' c b * Zt.adjugate b (Fin.last r) = (U' * Zt.adjugate) c (Fin.last r) :=
    (Matrix.mul_apply).symm
  rw [h1, hadj, ← Matrix.mul_assoc, hU'adj, Matrix.one_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp [Matrix.conjTranspose_apply, hV2]
  · intro d _ hd
    have hlt : d < Fin.last r := lt_of_le_of_ne (Fin.le_last d) hd
    simp [Matrix.conjTranspose_apply, hV1 _ _ hlt]
  · intro h
    exact absurd (Finset.mem_univ _) h
end PI.UnitaryGroupMassFormula.GsFr
