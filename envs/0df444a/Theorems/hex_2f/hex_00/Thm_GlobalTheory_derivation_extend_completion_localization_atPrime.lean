-- Prove2me | Theorems.hex_2f.hex_00.Thm_GlobalTheory_derivation_extend_completion_localization_atPrime
-- name    : GlobalTheory.derivation_extend_completion_localization_atPrime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:35.19216+00:00
-- url     : https://prove2.me/theorems/2f0072fe-8880-585b-a7c5-c9021c13ab9a
-- title:
--   Global Theory: derivation extend completion localization at Prime
-- statement:
--   The Global Theory construction uses the derivation extend completion localization at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationExtendAdicCompletionLocalization.lean#L26-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationExtendAdicCompletionLocalization.lean#L26-L56

import Mathlib
import Definitions.hex_fc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationExtendLocalizationAtPrime
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_2b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtendAdicCompletionLocalization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
noncomputable section
open GlobalTheory

theorem GlobalTheory.derivation_extend_completion_localization_atPrime (S : Type) [CommRing S] (P : Ideal S)
    [P.IsPrime] (d : Derivation ℤ S S) :
    ∃ D : Derivation ℤ (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P))
      (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)),
      ∀ x, D (algebraMap S _ x) = algebraMap S _ (d x) := by sorry
