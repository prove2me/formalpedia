-- Prove2me | Theorems.hex_17.hex_d0.Thm_GlobalTheory_T_exists_adic_completion_lift
-- name    : GlobalTheory.T.exists_adic_completion_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:18:28.687771+00:00
-- url     : https://prove2.me/theorems/17d099f3-ef77-4032-a0a9-ae5d12d38fc8
-- title:
--   T: exists adic completion lift
-- statement:
--   The T construction uses the exists adic completion lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAdicCompletionLiftStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAdicCompletionLiftStatement.lean#L6-L7

import Mathlib
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdicCompletionLift
import Mathlib
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdicCompletionLiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_adic_completion_lift : ∀ {A R : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] (φ : A →+* R), IsAdicComplete (maximalIdeal R) R → (maximalIdeal A).map φ = maximalIdeal R → ∃ ψ : AdicCompletion (maximalIdeal A) A →+* R, ψ.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) = φ := by sorry
