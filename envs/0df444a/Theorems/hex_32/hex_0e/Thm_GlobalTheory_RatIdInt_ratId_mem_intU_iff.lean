-- Prove2me | Theorems.hex_32.hex_0e.Thm_GlobalTheory_RatIdInt_ratId_mem_intU_iff
-- name    : GlobalTheory.RatIdInt.ratId_mem_intU_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:28:38.379803+00:00
-- url     : https://prove2.me/theorems/320e623a-b030-4423-9144-7c5021d16ba1
-- title:
--   Rat Id Int: rat Id mem int U iff
-- statement:
--   The Rat Id Int construction uses the rat Id mem int U iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalIdeleIntegralIffUnit.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalIdeleIntegralIffUnit.lean#L26-L30

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ff.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalIdeleIntegralIffUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.RatIdInt

theorem GlobalTheory.RatIdInt.ratId_mem_intU_iff : ∀ (L : Type) [Field L] [NumberField L] (a : Lˣ),
    ratId ℚ L a ∈ intU ℚ L ↔ IsIntegral ℤ (a : L) ∧ IsIntegral ℤ ((a⁻¹ : Lˣ) : L) := by sorry
