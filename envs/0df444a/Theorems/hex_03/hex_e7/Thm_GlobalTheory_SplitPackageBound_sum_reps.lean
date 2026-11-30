-- Prove2me | Theorems.hex_03.hex_e7.Thm_GlobalTheory_SplitPackageBound_sum_reps
-- name    : GlobalTheory.SplitPackageBound.sum_reps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:32:34.205779+00:00
-- url     : https://prove2.me/theorems/03e72ce7-069d-4ee6-946f-42447bd7862b
-- title:
--   Split Package Bound: sum reps
-- statement:
--   The Split Package Bound construction uses the sum reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitPrimeDepthContentBoundProof.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitPrimeDepthContentBoundProof.lean#L11-L22

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_e5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthContentBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth
open scoped BigOperators
open GlobalTheory GlobalTheory.SplitPackageBound

theorem GlobalTheory.SplitPackageBound.sum_reps {M : Type} [AddCommMonoid M] (P : RF.Par) (Z : Finset P.Pl)
    (h : RF.IsReps P Z) (W : P.Pl → M) :
    ∑ z ∈ Z, ∑ a, RF.alongOrb P z W a = ∑ z, W z := by sorry
