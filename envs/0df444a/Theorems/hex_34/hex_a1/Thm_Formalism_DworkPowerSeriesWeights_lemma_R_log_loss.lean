-- Prove2me | Theorems.hex_34.hex_a1.Thm_Formalism_DworkPowerSeriesWeights_lemma_R_log_loss
-- name    : Formalism.DworkPowerSeriesWeights.lemma_R_log_loss
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:03:13.028709+00:00
-- url     : https://prove2.me/theorems/34a1fe84-92fd-40fb-b34b-a70990665479
-- title:
--   Dwork Power Series Weights: lemma R log loss
-- statement:
--   The Dwork Power Series Weights construction uses the lemma R log loss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/LemmaRA.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/LemmaRA.lean#L170-L172

import Definitions.hex_bf.hex_33.Def_Formalism_GaussJetBounds_OneLetterRadius
import Definitions.hex_81.hex_f7.Def_Formalism_GaussJetBounds_StatementG
import Definitions.hex_01.hex_e7.Def_Formalism_GaussJetBounds_GaussJetProofs_LemmaRA
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u v
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds

theorem Formalism.DworkPowerSeriesWeights.lemma_R_log_loss : LemmaRA.{u, v} := by sorry
