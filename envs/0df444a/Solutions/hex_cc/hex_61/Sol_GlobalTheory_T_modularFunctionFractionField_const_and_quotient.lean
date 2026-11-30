-- Prove2me | solution 1 for GlobalTheory.T.modularFunctionFractionField_const_and_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:27.223461+00:00
-- url     : https://prove2.me/submissions/307b2ca8-66f9-4390-beea-c03d161addfd

import Mathlib
import Definitions.hex_7d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldConstAndQuotient
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_27.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldConstAndQuotientStatement
import Theorems.hex_d5.hex_4b.Thm_GlobalTheory_FN_frac_const_and_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Frac Ω ε), (∀ c : Ω, T.an (algebraMap Ω T.K c) = ((fun _ => ε c : ℂ → ℂ) : Mero)) ∧ ∀ f : T.K, ∃ a b : ℂ → ℂ, DifferentiableOn ℂ a Hs ∧ DifferentiableOn ℂ b Hs ∧ (b : Mero) ≠ 0 ∧ T.an f * (b : Mero) = (a : Mero) := by
  first | exact @GlobalTheory.FN.frac_const_and_quot | exact GlobalTheory.FN.frac_const_and_quot | (intros; apply GlobalTheory.FN.frac_const_and_quot <;> assumption)
end _root_.GlobalTheory.T
