-- Prove2me | Theorems.hex_26.hex_86.Thm_GlobalTheory_exists_maximalIdeal_adicCompletion_lift
-- name    : GlobalTheory.exists_maximalIdeal_adicCompletion_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:25:38.180548+00:00
-- url     : https://prove2.me/theorems/2686cd17-2f92-4d70-bf32-49e5b6032f7b
-- title:
--   Global Theory: exists maximal Ideal adic Completion lift
-- statement:
--   The Global Theory construction uses the exists maximal Ideal adic Completion lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAdicCompletionLift.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAdicCompletionLift.lean#L7-L14

import Mathlib
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdicCompletionLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.exists_maximalIdeal_adicCompletion_lift :
    ∀ {A R : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] (φ : A →+* R),
      IsAdicComplete (maximalIdeal R) R → (maximalIdeal A).map φ = maximalIdeal R →
      ∃ ψ : AdicCompletion (maximalIdeal A) A →+* R,
        ψ.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) = φ := by sorry
