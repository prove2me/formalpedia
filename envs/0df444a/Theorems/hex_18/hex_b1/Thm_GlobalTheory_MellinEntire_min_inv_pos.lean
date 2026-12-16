-- Prove2me | Theorems.hex_18.hex_b1.Thm_GlobalTheory_MellinEntire_min_inv_pos
-- name    : GlobalTheory.MellinEntire.min_inv_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:45:21.992676+00:00
-- url     : https://prove2.me/theorems/18b18f7d-a641-58c7-ae30-40144afb0ca2
-- title:
--   Mellin Entire: min inv pos
-- statement:
--   The Mellin Entire construction uses the min inv pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MellinTypeIntegralEntireOfRapidDecay.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MellinTypeIntegralEntireOfRapidDecay.lean#L10-L10

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_53.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinTypeIntegralEntireOfRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.MellinEntire

theorem GlobalTheory.MellinEntire.min_inv_pos {t : ℝ} (ht : 0 < t) : 0 < min t t⁻¹ := by sorry
