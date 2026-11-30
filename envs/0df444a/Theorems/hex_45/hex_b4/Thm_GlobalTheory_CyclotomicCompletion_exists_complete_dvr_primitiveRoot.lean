-- Prove2me | Theorems.hex_45.hex_b4.Thm_GlobalTheory_CyclotomicCompletion_exists_complete_dvr_primitiveRoot
-- name    : GlobalTheory.CyclotomicCompletion.exists_complete_dvr_primitiveRoot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:54:02.899522+00:00
-- url     : https://prove2.me/theorems/45b4fff3-f0db-4ba7-a241-1ee145fad52e
-- title:
--   Cyclotomic Completion: exists complete dvr primitive Root
-- statement:
--   The Cyclotomic Completion construction uses the exists complete dvr primitive Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompleteDvrPrimitiveRoot.lean#L23-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompleteDvrPrimitiveRoot.lean#L23-L52

import Mathlib
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_a9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompleteDvrPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open GlobalTheory GlobalTheory.CyclotomicCompletion

theorem GlobalTheory.CyclotomicCompletion.exists_complete_dvr_primitiveRoot : ∀ l : ℕ, l.Prime → ∃ (O : Type) (_ : CommRing O)
    (_ : IsDomain O) (_ : IsDiscreteValuationRing O)
    (_ : IsAdicComplete (IsLocalRing.maximalIdeal O) O) (_ : CharZero O),
    ¬ IsUnit (l : O) ∧ ∃ ζ : O, IsPrimitiveRoot ζ l := by sorry
