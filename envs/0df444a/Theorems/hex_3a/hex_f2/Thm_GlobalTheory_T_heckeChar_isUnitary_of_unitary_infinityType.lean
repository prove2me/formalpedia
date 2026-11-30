-- Prove2me | Theorems.hex_3a.hex_f2.Thm_GlobalTheory_T_heckeChar_isUnitary_of_unitary_infinityType
-- name    : GlobalTheory.T.heckeChar_isUnitary_of_unitary_infinityType
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:39:00.581128+00:00
-- url     : https://prove2.me/theorems/3af25f7a-8a7a-5e0a-8dc5-3a92125bea22
-- title:
--   T: hecke Char is Unitary of unitary infinity Type
-- statement:
--   The T construction uses the hecke Char is Unitary of unitary infinity Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeCharIsUnitaryOfUnitaryInfinityTypeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeCharIsUnitaryOfUnitaryInfinityTypeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_05.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharIsUnitaryOfUnitaryInfinityType
import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharIsUnitaryOfUnitaryInfinityTypeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeChar_isUnitary_of_unitary_infinityType : ∀ (L : Type) [Field L] [NumberField L] (χ : Formalism.L2.Host.HChar L) {I : Type} [Fintype I] (φ : I → L →+* ℂ) (n : I → ℤ), χ.HasInf φ n → χ.IsUnitary := by sorry
