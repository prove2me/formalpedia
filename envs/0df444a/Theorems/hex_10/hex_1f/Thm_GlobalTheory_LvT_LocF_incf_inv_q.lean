-- Prove2me | Theorems.hex_10.hex_1f.Thm_GlobalTheory_LvT_LocF_incf_inv_q
-- name    : GlobalTheory.LvT.LocF.incf_inv_q
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:54.837782+00:00
-- url     : https://prove2.me/theorems/101fa614-ef1d-5889-a65f-c73ad0e25df0
-- title:
--   Loc F: incf inv q
-- statement:
--   The Loc F construction uses the incf inv q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L16-L18

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}

theorem GlobalTheory.LvT.LocF.incf_inv_q : ((q : Lc.K))⁻¹ ∉ Lc.O := by sorry
