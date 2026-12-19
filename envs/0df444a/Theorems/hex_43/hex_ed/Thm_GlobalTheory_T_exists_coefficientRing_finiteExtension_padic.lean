-- Prove2me | Theorems.hex_43.hex_ed.Thm_GlobalTheory_T_exists_coefficientRing_finiteExtension_padic
-- name    : GlobalTheory.T.exists_coefficientRing_finiteExtension_padic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:09:29.136587+00:00
-- url     : https://prove2.me/theorems/43ed256f-1122-5551-90c4-7aa92c79fe1b
-- title:
--   T: exists coefficient Ring finite Extension padic
-- statement:
--   The T construction uses the exists coefficient Ring finite Extension padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCoefficientRingFiniteExtensionPadicStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCoefficientRingFiniteExtensionPadicStatement.lean#L7-L8

import Mathlib
import Definitions.hex_da.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoefficientRingFiniteExtensionPadic
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_e1.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoefficientRingFiniteExtensionPadicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_coefficientRing_finiteExtension_padic : ∀ (l : ℕ) [Fact l.Prime] (E : IntermediateField ℚ_[l] (Qbar l)), FiniteDimensional ℚ_[l] E → ∃ c : Coef l, ∀ x : Qbar l, x ∈ c.O ↔ x ∈ E ∧ ‖x‖ ≤ 1 := by sorry
