-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.evPt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:07:59.422664+00:00
-- url     : https://prove2.me/submissions/d2d411e2-8276-46ca-867f-2a2b43cbd0e5

import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
import Definitions.hex_f9.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_VmulCommEvPt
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
theorem _root_.solution (τ : L →+* ℂ) (g h : GL (Fin n) ℂ) : evPt τ (g * h) = vmul (evPt τ g) (evPt τ h) := by
  funext p
  obtain ⟨σ, i, j⟩ := p
  by_cases h1 : σ = τ
  · subst h1
    simp [vmul, evPt, Matrix.mul_apply]
  · by_cases h2 : σ = ComplexEmbedding.conjugate τ
    · subst h2
      simp [vmul, evPt, conj_ne τ, Matrix.mul_apply, mul_comm]
    · simp [vmul, evPt, h1, h2]
end PI.UnitaryGroupMassFormula.HwConjInf
