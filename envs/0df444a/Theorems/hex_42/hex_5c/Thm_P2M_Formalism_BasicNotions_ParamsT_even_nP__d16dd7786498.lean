-- Prove2me | Theorems.hex_42.hex_5c.Thm_P2M_Formalism_BasicNotions_ParamsT_even_nP__d16dd7786498
-- name    : P2M_Formalism_BasicNotions_ParamsT_even_nP__d16dd7786498
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:54:22.861832+00:00
-- url     : https://prove2.me/theorems/425c0db2-3f8e-4d81-9838-a9391f2acb7c
-- title:
--   P2 M Formalism Basic Notions Params T even n P  d16dd7786498: P2 M Formalism Basic Notions Params T even n P  d16dd7786498
-- statement:
--   The P2 M Formalism Basic Notions Params T even n P  d16dd7786498 construction uses the P2 M Formalism Basic Notions Params T even n P  d16dd7786498 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L139-L140

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField LevelStarExponents

theorem P2M_Formalism_BasicNotions_ParamsT_even_nP__d16dd7786498 {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) : Even T.nP := by sorry

alias «Formalism».«BasicNotions».«ParamsT».«even_nP₂» := P2M_Formalism_BasicNotions_ParamsT_even_nP__d16dd7786498
