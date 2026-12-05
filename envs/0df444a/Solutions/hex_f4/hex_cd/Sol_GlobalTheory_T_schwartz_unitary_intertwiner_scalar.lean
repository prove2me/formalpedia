-- Prove2me | solution 1 for GlobalTheory.T.schwartz_unitary_intertwiner_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:30.0728+00:00
-- url     : https://prove2.me/submissions/2b30a8eb-db1b-45d5-b1ed-4374b8e399f2

import Mathlib
import Definitions.hex_76.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzUnitaryIntertwinerScalar
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzUnitaryIntertwinerScalarStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e1.hex_6c.Thm_GlobalTheory_RealWeil_SchurSchwartz_schur_schwartz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (l : Type) [Fintype l] (U : GlobalTheory.RealWeil.Sch l →ₗ[ℂ] GlobalTheory.RealWeil.Sch l),
    (∀ (w : l ⊕ l → ℝ) (h h₁ : GlobalTheory.RealWeil.Sch l), ⇑h₁ = GlobalTheory.RealWeil.rhoFun w ⇑h →
      ⇑(U h₁) = GlobalTheory.RealWeil.rhoFun w ⇑(U h)) →
    (∀ h : GlobalTheory.RealWeil.Sch l, ∫⁻ x, ‖U h x‖ₑ ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ 2) →
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ h, U h = a • h := by
  first | exact @GlobalTheory.RealWeil.SchurSchwartz.schur_schwartz | exact GlobalTheory.RealWeil.SchurSchwartz.schur_schwartz | (intros; apply GlobalTheory.RealWeil.SchurSchwartz.schur_schwartz <;> assumption)
end _root_.GlobalTheory.T
