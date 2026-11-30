-- Prove2me | Theorems.hex_3f.hex_0a.Thm_GlobalTheory_LvT_LocF_incf_inv_mem
-- name    : GlobalTheory.LvT.LocF.incf_inv_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:54.278471+00:00
-- url     : https://prove2.me/theorems/3f0a1608-0008-5282-b6a4-7e53b37e91b4
-- title:
--   Loc F: incf inv mem
-- statement:
--   The Loc F construction uses the incf inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L20-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L20-L45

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

theorem GlobalTheory.LvT.LocF.incf_inv_mem (a : Lc.O) (ha : Lc.res a ≠ 0) : (a : Lc.K) ≠ 0 ∧ (a : Lc.K)⁻¹ ∈ Lc.O := by sorry
