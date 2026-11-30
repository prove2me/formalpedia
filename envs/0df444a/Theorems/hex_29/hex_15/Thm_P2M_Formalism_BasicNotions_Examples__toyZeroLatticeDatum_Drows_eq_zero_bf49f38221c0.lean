-- Prove2me | Theorems.hex_29.hex_15.Thm_P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_Drows_eq_zero_bf49f38221c0
-- name    : P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_Drows_eq_zero_bf49f38221c0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:39.223565+00:00
-- url     : https://prove2.me/theorems/29159e41-3a78-46f7-9cd7-e1be233df29c
-- title:
--   P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum Drows eq zero bf49f38221c0: P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum Drows eq zero bf49f38221c0
-- statement:
--   The P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum Drows eq zero bf49f38221c0 construction uses the P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum Drows eq zero bf49f38221c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L323-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L323-L323

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]
variable (K : Type) [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_Drows_eq_zero_bf49f38221c0 : (toyZeroLatticeDatum K).Drows = 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«toyZeroLatticeDatum_Drows_eq_zero» := P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_Drows_eq_zero_bf49f38221c0
