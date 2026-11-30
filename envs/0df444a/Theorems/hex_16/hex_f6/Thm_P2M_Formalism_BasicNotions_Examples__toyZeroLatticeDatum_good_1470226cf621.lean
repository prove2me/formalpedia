-- Prove2me | Theorems.hex_16.hex_f6.Thm_P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_good_1470226cf621
-- name    : P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_good_1470226cf621
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:57:14.694493+00:00
-- url     : https://prove2.me/theorems/16f63063-6e19-5ed0-ae87-12faab77f0ab
-- title:
--   P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum good 1470226cf621: P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum good 1470226cf621
-- statement:
--   The P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum good 1470226cf621 construction uses the P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum good 1470226cf621 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L320-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L320-L321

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

theorem P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_good_1470226cf621 : (toyZeroLatticeDatum K).RR.Good ∧ ∀ u, ((toyZeroLatticeDatum K).Nu u).Good := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«toyZeroLatticeDatum_good» := P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_good_1470226cf621
