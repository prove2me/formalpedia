-- Prove2me | Theorems.hex_1f.hex_f4.Thm_P2M_Formalism_BasicNotions_Examples__trivialPeriodMap_ptilCol_2aeb73ccc12e
-- name    : P2M_Formalism_BasicNotions_Examples__trivialPeriodMap_ptilCol_2aeb73ccc12e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:55:48.92114+00:00
-- url     : https://prove2.me/theorems/1ff48ba4-ca10-4e01-8ede-c25f5a028992
-- title:
--   P2 M Formalism Basic Notions Examples  trivial Period Map ptil Col 2aeb73ccc12e: P2 M Formalism Basic Notions Examples  trivial Period Map ptil Col 2aeb73ccc12e
-- statement:
--   The P2 M Formalism Basic Notions Examples  trivial Period Map ptil Col 2aeb73ccc12e construction uses the P2 M Formalism Basic Notions Examples  trivial Period Map ptil Col 2aeb73ccc12e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L260-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L260-L261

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

theorem P2M_Formalism_BasicNotions_Examples__trivialPeriodMap_ptilCol_2aeb73ccc12e (φ : (emptyColumnChain Tau).cls 0 → (emptyColumnChain Tau).Y 0 → ℂ) (F : Z0) :
    (trivialPeriodMap Tau).PtilCol φ F = 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«trivialPeriodMap_ptilCol» := P2M_Formalism_BasicNotions_Examples__trivialPeriodMap_ptilCol_2aeb73ccc12e
