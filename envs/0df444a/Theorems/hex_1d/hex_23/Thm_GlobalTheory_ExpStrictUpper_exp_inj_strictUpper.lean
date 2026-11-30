-- Prove2me | Theorems.hex_1d.hex_23.Thm_GlobalTheory_ExpStrictUpper_exp_inj_strictUpper
-- name    : GlobalTheory.ExpStrictUpper.exp_inj_strictUpper
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:07:25.889223+00:00
-- url     : https://prove2.me/theorems/1d23a906-6d26-5b37-a4f1-80fc8f0e6ccd
-- title:
--   Exp Strict Upper: exp inj strict Upper
-- statement:
--   The Exp Strict Upper construction uses the exp inj strict Upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExpInjectiveStrictUpperTriangular.lean#L47-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExpInjectiveStrictUpperTriangular.lean#L47-L91

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Definitions.hex_85.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExpInjectiveStrictUpperTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory GlobalTheory.ExpStrictUpper

theorem GlobalTheory.ExpStrictUpper.exp_inj_strictUpper : ∀ (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℂ),
    (∀ i j, j ≤ i → X i j = 0) → (∀ i j, j ≤ i → Y i j = 0) →
    NormedSpace.exp X = NormedSpace.exp Y → X = Y := by sorry
