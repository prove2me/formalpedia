-- Prove2me | Theorems.hex_0a.hex_9f.Thm_P2M_Formalism_BasicNotions_Examples__ND_gHtupW_bdb483b88033
-- name    : P2M_Formalism_BasicNotions_Examples__ND_gHtupW_bdb483b88033
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:32:41.606593+00:00
-- url     : https://prove2.me/theorems/0a9fe9e7-8dd5-4e02-9029-0662adc1bb35
-- title:
--   P2 M Formalism Basic Notions Examples  ND g Htup W bdb483b88033: P2 M Formalism Basic Notions Examples  ND g Htup W bdb483b88033
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND g Htup W bdb483b88033 construction uses the P2 M Formalism Basic Notions Examples  ND g Htup W bdb483b88033 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialLocalDataRank.lean#L75-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialLocalDataRank.lean#L75-L85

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
open Formalism.MainNotions.G

theorem P2M_Formalism_BasicNotions_Examples__ND_gHtupW_bdb483b88033 (p : ℕ) (L : (emptyPlaces p).Tup) :
    (emptyPlaces p).HtupW L = Submodule.span ℤ_[3] {(1 : (emptyPlaces p).Xsp)} := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«gHtupW» := P2M_Formalism_BasicNotions_Examples__ND_gHtupW_bdb483b88033
