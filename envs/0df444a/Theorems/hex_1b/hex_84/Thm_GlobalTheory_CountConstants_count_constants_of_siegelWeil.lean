-- Prove2me | Theorems.hex_1b.hex_84.Thm_GlobalTheory_CountConstants_count_constants_of_siegelWeil
-- name    : GlobalTheory.CountConstants.count_constants_of_siegelWeil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:54:16.588374+00:00
-- url     : https://prove2.me/theorems/1b844a1b-fb8f-52cd-81ae-86f9930511ed
-- title:
--   Count Constants: count constants of siegel Weil
-- statement:
--   The Count Constants construction uses the count constants of siegel Weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountConstantsOfSiegelWeil.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountConstantsOfSiegelWeil.lean#L11-L24

import Mathlib
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_5f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTypedOfVolumeStep
import Definitions.hex_75.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeStepOfSiegelWeil
import Definitions.hex_34.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountConstantsOfSiegelWeil
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.S MeasureTheory
open GlobalTheory GlobalTheory.CountConstants

theorem GlobalTheory.CountConstants.count_constants_of_siegelWeil :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∃ (c30 : List ℝ → Formalism.MainNotions.S.CountingConstants) (cIc : ℝ),
      (∀ {eps : ℝ} (Fm : FamP eps), 0 ≤ (c30 Fm.cOut).C ∧ 2 * (Fm.CYL + 1) ≤ (c30 Fm.cOut).A) ∧ 0 < cIc ∧
      (∀ {eps : ℝ} (Fm : FamP eps), cIc ≤ (c30 Fm.cOut).c) ∧
      ∀ (P : ∀ I : AutInst, Measure I.Gf → ℕ → (I.Gf → ℂ) → Prop) {eps : ℝ} (Fm : FamP eps),
        CountE.CountAllPointsClass P Fm (c30 Fm.cOut).n0 (c30 Fm.cOut).A (c30 Fm.cOut).C (c30 Fm.cOut).c (c30 Fm.cOut).cb := by sorry
