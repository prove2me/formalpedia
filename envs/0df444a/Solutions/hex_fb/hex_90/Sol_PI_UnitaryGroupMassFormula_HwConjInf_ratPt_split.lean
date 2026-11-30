-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.ratPt_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:07:32.601726+00:00
-- url     : https://prove2.me/submissions/6a47b1ac-fde2-4c71-bb00-298cb47f164a

import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
import Definitions.hex_f9.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_VmulCommEvPt
import Theorems.hex_e0.hex_b8.Thm_PI_UnitaryGroupMassFormula_HwConjInf_conj_ratPt
import Theorems.hex_58.hex_03.Thm_PI_UnitaryGroupMassFormula_HwConjInf_trivAt_conj
import Theorems.hex_0f.hex_af.Thm_PI_UnitaryGroupMassFormula_HwConjInf_conj_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution (τ : L →+* ℂ) (γ₀ : GL (Fin n) L) (hg : γ₀ ∈ GQ0 L n) :
    ratPt (γ₀ : Matrix (Fin n) (Fin n) L) =
      vmul (trivAt τ (ratPt (γ₀ : Matrix (Fin n) (Fin n) L))) (evPt τ (Matrix.GeneralLinearGroup.map τ γ₀)) := by
  funext p
  obtain ⟨σ, i, j⟩ := p
  by_cases h1 : σ = τ
  · subst h1
    simp [vmul, trivAt, evPt, ratPt]
  · by_cases h2 : σ = ComplexEmbedding.conjugate τ
    · subst h2
      have e1 : ∀ k, trivAt τ (ratPt (γ₀ : Matrix (Fin n) (Fin n) L)) (ComplexEmbedding.conjugate τ, i, k) =
          if i = k then 1 else 0 := fun k => trivAt_conj τ _ i k
      have e2 : ∀ k, evPt τ (Matrix.GeneralLinearGroup.map τ γ₀) (ComplexEmbedding.conjugate τ, k, j) =
          ((Matrix.GeneralLinearGroup.map τ γ₀)⁻¹).val j k := fun k => by
        simp only [evPt, conj_ne τ, if_false, if_true]
      simp only [vmul, e1, e2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      show (ComplexEmbedding.conjugate τ) (γ₀.val i j) = _
      rw [conj_ratPt γ₀ hg, ← map_inv]
      rfl
    · simp [vmul, trivAt, evPt, ratPt, h1, h2]
end PI.UnitaryGroupMassFormula.HwConjInf
