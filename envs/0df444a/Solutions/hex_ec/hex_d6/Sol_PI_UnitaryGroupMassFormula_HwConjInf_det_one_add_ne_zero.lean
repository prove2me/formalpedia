-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.det_one_add_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:18:46.120109+00:00
-- url     : https://prove2.me/submissions/27ab8e22-6a36-4fa6-8780-27e5d2b5c6a1

import Definitions.hex_60.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensStepOf
import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {n : ℕ}
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = -X) : (1 + X).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : X *ᵥ v = -v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hXv
    exact (neg_eq_of_add_eq_zero_right hXv).symm
  have h2 : Xᴴ *ᵥ v = v := by rw [hX, Matrix.neg_mulVec, h1, neg_neg]
  have h3 : star v ᵥ* X = star v := by
    have := Matrix.star_mulVec Xᴴ v
    rw [Matrix.conjTranspose_conjTranspose, h2] at this
    exact this.symm
  have h4 : star v ⬝ᵥ v = -(star v ⬝ᵥ v) := by
    calc star v ⬝ᵥ v = (star v ᵥ* X) ⬝ᵥ v := by rw [h3]
      _ = star v ⬝ᵥ (X *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = -(star v ⬝ᵥ v) := by rw [h1, dotProduct_neg]
  have h5 : star v ⬝ᵥ v = 0 := by linear_combination h4 / 2
  exact hv (dotProduct_star_self_eq_zero.1 h5)
end PI.UnitaryGroupMassFormula.HwConjInf
