-- Prove2me | Theorems.hex_37.hex_f2.Thm_GlobalTheory_T_unitary_adelic_quotient_volume_pos_lt_top
-- name    : GlobalTheory.T.unitary_adelic_quotient_volume_pos_lt_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:39:21.976636+00:00
-- url     : https://prove2.me/theorems/37f29442-6028-56da-96fb-ef388849819f
-- title:
--   T: unitary adelic quotient volume pos lt top
-- statement:
--   The T construction uses the unitary adelic quotient volume pos lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryAdelicQuotientVolumePosLtTopStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryAdelicQuotientVolumePosLtTopStatement.lean#L6-L7

import Mathlib
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAdelicQuotientVolumePosLtTop
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_d4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAdelicQuotientVolumePosLtTopStatement
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_adelic_quotient_volume_pos_lt_top : VolumeStep → ∀ (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (fund : Set I.GA), I.IsFundDom (I.muA μf) fund → ∀ p q : ℕ, HasSig I p q → 2 ≤ p → 0 < I.muA μf fund ∧ I.muA μf fund < ⊤ := by sorry
