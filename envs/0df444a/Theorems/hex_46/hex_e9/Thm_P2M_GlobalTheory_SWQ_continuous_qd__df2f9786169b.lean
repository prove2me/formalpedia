-- Prove2me | Theorems.hex_46.hex_e9.Thm_P2M_GlobalTheory_SWQ_continuous_qd__df2f9786169b
-- name    : P2M_GlobalTheory_SWQ_continuous_qd__df2f9786169b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:41.030804+00:00
-- url     : https://prove2.me/theorems/46e96b21-316f-5d7b-aa3c-0cdc6bbcde3c
-- title:
--   P2 M Global Theory SWQ continuous qd  df2f9786169b: P2 M Global Theory SWQ continuous qd  df2f9786169b
-- statement:
--   The P2 M Global Theory SWQ continuous qd  df2f9786169b construction uses the P2 M Global Theory SWQ continuous qd  df2f9786169b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L147-L149

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SWQ

theorem P2M_GlobalTheory_SWQ_continuous_qd__df2f9786169b {F : Type} [Field F] [NumberField F] {N : ℕ} (a : Fin N → F) :
    Continuous (qd (AF F) a) := by sorry

alias «GlobalTheory».«SWQ».«continuous_qd'» := P2M_GlobalTheory_SWQ_continuous_qd__df2f9786169b
