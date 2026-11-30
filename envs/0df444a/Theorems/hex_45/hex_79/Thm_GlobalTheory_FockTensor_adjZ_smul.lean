-- Prove2me | Theorems.hex_45.hex_79.Thm_GlobalTheory_FockTensor_adjZ_smul
-- name    : GlobalTheory.FockTensor.adjZ_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:52:43.204063+00:00
-- url     : https://prove2.me/theorems/45790ab3-772a-44e6-928e-16737d427742
-- title:
--   Fock Tensor: adj Z smul
-- statement:
--   The Fock Tensor construction uses the adj Z smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SameBlockOfPosC.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SameBlockOfPosC.lean#L40-L43

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockTensor
open Formalism.BasicNotions.TH Matrix

theorem GlobalTheory.FockTensor.adjZ_smul {p q : ℕ} (c : ℂ) (Z : Mat p q) : adjZ (c • Z) = star c • adjZ Z := by sorry
