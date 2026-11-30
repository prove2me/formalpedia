-- Prove2me | Theorems.hex_04.hex_f5.Thm_P2M_Formalism_BasicNotions_Examples__ND_trivialColumns_du_eq_one_4a81ec03a0f6
-- name    : P2M_Formalism_BasicNotions_Examples__ND_trivialColumns_du_eq_one_4a81ec03a0f6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:57:49.895181+00:00
-- url     : https://prove2.me/theorems/04f5e0e4-9827-573c-b5a7-fdf3f8f76c88
-- title:
--   P2 M Formalism Basic Notions Examples  ND trivial Columns du eq one 4a81ec03a0f6: P2 M Formalism Basic Notions Examples  ND trivial Columns du eq one 4a81ec03a0f6
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND trivial Columns du eq one 4a81ec03a0f6 construction uses the P2 M Formalism Basic Notions Examples  ND trivial Columns du eq one 4a81ec03a0f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialColumnsRamifiedTop.lean#L224-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TrivialColumnsRamifiedTop.lean#L224-L227

import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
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
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]

theorem P2M_Formalism_BasicNotions_Examples__ND_trivialColumns_du_eq_one_4a81ec03a0f6 (hT2 : T ≠ 2) (Dst : ℝ) (hD : 0 < Dst) : (baseColumnsAt Tau T Dst hD).du = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«trivialColumns_du_eq_one» := P2M_Formalism_BasicNotions_Examples__ND_trivialColumns_du_eq_one_4a81ec03a0f6
