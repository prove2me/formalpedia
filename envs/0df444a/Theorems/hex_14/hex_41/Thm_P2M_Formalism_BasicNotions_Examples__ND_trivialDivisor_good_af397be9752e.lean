-- Prove2me | Theorems.hex_14.hex_41.Thm_P2M_Formalism_BasicNotions_Examples__ND_trivialDivisor_good_af397be9752e
-- name    : P2M_Formalism_BasicNotions_Examples__ND_trivialDivisor_good_af397be9752e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:58:48.201038+00:00
-- url     : https://prove2.me/theorems/1441e443-920f-5183-88b9-a28c9d34c18e
-- title:
--   P2 M Formalism Basic Notions Examples  ND trivial Divisor good af397be9752e: P2 M Formalism Basic Notions Examples  ND trivial Divisor good af397be9752e
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND trivial Divisor good af397be9752e construction uses the P2 M Formalism Basic Notions Examples  ND trivial Divisor good af397be9752e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialLocalDataRank.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialLocalDataRank.lean#L39-L40

import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_9e.hex_0e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GPlacesExampleNatAct
import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (K : Type) [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_BasicNotions_Examples__ND_trivialDivisor_good_af397be9752e : (div1 K).RR.Good ∧ ∀ u, ((div1 K).Nu u).Good := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«trivialDivisor_good» := P2M_Formalism_BasicNotions_Examples__ND_trivialDivisor_good_af397be9752e
