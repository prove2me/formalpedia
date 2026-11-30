-- Prove2me | Theorems.hex_15.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__ND_not_isGood_const_687a0daca95e
-- name    : P2M_Formalism_BasicNotions_Examples__ND_not_isGood_const_687a0daca95e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:34:00.480734+00:00
-- url     : https://prove2.me/theorems/15b8b6f2-7439-4ef8-956d-3fa586f3ab69
-- title:
--   P2 M Formalism Basic Notions Examples  ND not is Good const 687a0daca95e: P2 M Formalism Basic Notions Examples  ND not is Good const 687a0daca95e
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND not is Good const 687a0daca95e construction uses the P2 M Formalism Basic Notions Examples  ND not is Good const 687a0daca95e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L211-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L211-L223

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
open Polynomial

theorem P2M_Formalism_BasicNotions_Examples__ND_not_isGood_const_687a0daca95e {N g : ℕ} [Fact g.Prime] {PP J : Type} (f : (ZMod g)[X])
    (χ : PP → J → (ZMod g)ˣ) : ¬ Formalism.CyclotomicNorms.IsGood N g (fun _ : PP => f) χ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«not_isGood_const» := P2M_Formalism_BasicNotions_Examples__ND_not_isGood_const_687a0daca95e
