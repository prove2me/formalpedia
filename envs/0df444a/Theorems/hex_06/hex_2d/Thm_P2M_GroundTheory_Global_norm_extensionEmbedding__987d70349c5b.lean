-- Prove2me | Theorems.hex_06.hex_2d.Thm_P2M_GroundTheory_Global_norm_extensionEmbedding__987d70349c5b
-- name    : P2M_GroundTheory_Global_norm_extensionEmbedding__987d70349c5b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:40.39118+00:00
-- url     : https://prove2.me/theorems/062ddcab-3618-51a5-ba8d-c205148a81b2
-- title:
--   P2 M Ground Theory Global norm extension Embedding  987d70349c5b: P2 M Ground Theory Global norm extension Embedding  987d70349c5b
-- statement:
--   The P2 M Ground Theory Global norm extension Embedding  987d70349c5b construction uses the P2 M Ground Theory Global norm extension Embedding  987d70349c5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsInverse.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsInverse.lean#L47-L49

import Mathlib
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace InfinitePlace.Completion Complex
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]

theorem P2M_GroundTheory_Global_norm_extensionEmbedding__987d70349c5b (w : InfinitePlace K) (a : w.Completion) :
    ‖extensionEmbedding w a‖ = ‖a‖ := by sorry

alias «GroundTheory».«Global».«norm_extensionEmbedding'» := P2M_GroundTheory_Global_norm_extensionEmbedding__987d70349c5b
