-- Prove2me | Theorems.hex_16.hex_c2.Thm_P2M_Formalism_BasicNotions_Examples__ND_chain1_K_2e2efd23d682
-- name    : P2M_Formalism_BasicNotions_Examples__ND_chain1_K_2e2efd23d682
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:04:20.85904+00:00
-- url     : https://prove2.me/theorems/16c239fc-ff45-5128-bb9c-39dfa531e0b7
-- title:
--   P2 M Formalism Basic Notions Examples  ND chain1 K 2e2efd23d682: P2 M Formalism Basic Notions Examples  ND chain1 K 2e2efd23d682
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND chain1 K 2e2efd23d682 construction uses the P2 M Formalism Basic Notions Examples  ND chain1 K 2e2efd23d682 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L20-L23

import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood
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

theorem P2M_Formalism_BasicNotions_Examples__ND_chain1_K_2e2efd23d682 (i : ℕ) (z : ℂ) : (chain1 Tau).K i (fun _ _ => z) = fun _ _ => z := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«chain1_K» := P2M_Formalism_BasicNotions_Examples__ND_chain1_K_2e2efd23d682
