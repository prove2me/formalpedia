-- Prove2me | Theorems.hex_07.hex_02.Thm_GlobalTheory_HypPrimVec_mem_dual_iff
-- name    : GlobalTheory.HypPrimVec.mem_dual_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:13.056274+00:00
-- url     : https://prove2.me/theorems/07025ff2-481f-4e03-a50c-acb26061d735
-- title:
--   Hyp Prim Vec: mem dual iff
-- statement:
--   The Hyp Prim Vec construction uses the mem dual iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimitiveVectorNormNegHyperbolicPair.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimitiveVectorNormNegHyperbolicPair.lean#L15-L18

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_09.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIdealCoprimeConjMulEqSpanSingletonStatement
import Definitions.hex_7e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimitiveVectorNormNegHyperbolicPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.HypPrimVec
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem GlobalTheory.HypPrimVec.mem_dual_iff (Λ : Submodule (𝓞 E) S.V) (x : S.V) :
    x ∈ Formalism.HermitianLatticesTheory.dual S.hT Λ ↔ ∀ y ∈ Λ, ∃ o : 𝓞 E, algebraMap (𝓞 E) E o = S.hT y x := by sorry
