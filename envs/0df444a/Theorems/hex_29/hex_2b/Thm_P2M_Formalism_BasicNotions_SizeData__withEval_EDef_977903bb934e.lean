-- Prove2me | Theorems.hex_29.hex_2b.Thm_P2M_Formalism_BasicNotions_SizeData__withEval_EDef_977903bb934e
-- name    : P2M_Formalism_BasicNotions_SizeData__withEval_EDef_977903bb934e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:42:51.883711+00:00
-- url     : https://prove2.me/theorems/292bbc57-7abe-496c-92d7-31ab0f9165a1
-- title:
--   P2 M Formalism Basic Notions Size Data  with Eval EDef 977903bb934e: P2 M Formalism Basic Notions Size Data  with Eval EDef 977903bb934e
-- statement:
--   The P2 M Formalism Basic Notions Size Data  with Eval EDef 977903bb934e construction uses the P2 M Formalism Basic Notions Size Data  with Eval EDef 977903bb934e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataErr.lean#L195-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataErr.lean#L195-L197

import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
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
open Formalism.FrobeniusOrbits Formalism.MainNotions.G NumberField IsDedekindDomain
open scoped BigOperators

theorem P2M_Formalism_BasicNotions_SizeData__withEval_EDef_977903bb934e {D : D7} (L : SizeData₂ D) (X : ErrX D) (K : Consts) (c : ErrC)
    (hs : ∀ u j w, w ∉ L.supp → Eval L X K c u j w = 0) : (L.withEval X K c hs).EDef X K c := by sorry

alias «Formalism».«BasicNotions».«SizeData₂».«withEval_EDef» := P2M_Formalism_BasicNotions_SizeData__withEval_EDef_977903bb934e
