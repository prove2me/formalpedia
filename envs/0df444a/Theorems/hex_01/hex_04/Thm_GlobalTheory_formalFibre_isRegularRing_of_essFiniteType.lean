-- Prove2me | Theorems.hex_01.hex_04.Thm_GlobalTheory_formalFibre_isRegularRing_of_essFiniteType
-- name    : GlobalTheory.formalFibre_isRegularRing_of_essFiniteType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:46:28.180485+00:00
-- url     : https://prove2.me/theorems/010450e3-bb7c-5293-9188-183bb1fd5ca3
-- title:
--   Global Theory: formal Fibre is Regular Ring of ess Finite Type
-- statement:
--   The Global Theory construction uses the formal Fibre is Regular Ring of ess Finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsRegularRingOfEssFiniteType.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsRegularRingOfEssFiniteType.lean#L9-L34

import Mathlib
import Definitions.hex_aa.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjLocalizationMvPolynomialOfEssFiniteTypStatement
import Definitions.hex_6c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularRingFormalFibreMvPolynomialPerfectStatement
import Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionTensorQuotientRingEquivStatement
import Definitions.hex_e7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingOfEssFiniteType
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.formalFibre_isRegularRing_of_essFiniteType :
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsRegularRing Λ] [PerfectField (FractionRing Λ)]
      (R K : Type) [CommRing R] [IsLocalRing R] [Algebra Λ R] [Algebra.EssFiniteType Λ R]
      [Field K] [Algebra R K] [Algebra.EssFiniteType R K],
      (∀ a : Λ, algebraMap R K (algebraMap Λ R a) = 0 → a = 0) →
      IsRegularRing (AdicCompletion (maximalIdeal R) R ⊗[R] K) := by sorry
