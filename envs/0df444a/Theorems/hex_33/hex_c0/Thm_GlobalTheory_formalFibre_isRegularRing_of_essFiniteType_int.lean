-- Prove2me | Theorems.hex_33.hex_c0.Thm_GlobalTheory_formalFibre_isRegularRing_of_essFiniteType_int
-- name    : GlobalTheory.formalFibre_isRegularRing_of_essFiniteType_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:02:31.446347+00:00
-- url     : https://prove2.me/theorems/33c0e17e-24d2-5d2f-a934-bc8e04fbfd00
-- title:
--   Global Theory: formal Fibre is Regular Ring of ess Finite Type int
-- statement:
--   The Global Theory construction uses the formal Fibre is Regular Ring of ess Finite Type int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsRegularRingEssFiniteTypeInt.lean#L12-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsRegularRingEssFiniteTypeInt.lean#L12-L55

import Mathlib
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingOfEssFiniteTypeStatement
import Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionTensorQuotientRingEquivStatement
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingEssFiniteTypeInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory

theorem GlobalTheory.formalFibre_isRegularRing_of_essFiniteType_int :
    ∀ (R K : Type) [CommRing R] [IsLocalRing R] [Algebra.EssFiniteType ℤ R] [Field K] [Algebra R K]
      [Algebra.EssFiniteType R K], IsRegularRing (AdicCompletion (maximalIdeal R) R ⊗[R] K) := by sorry
