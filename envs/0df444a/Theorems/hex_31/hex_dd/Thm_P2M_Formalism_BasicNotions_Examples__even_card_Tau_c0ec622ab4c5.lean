-- Prove2me | Theorems.hex_31.hex_dd.Thm_P2M_Formalism_BasicNotions_Examples__even_card_Tau_c0ec622ab4c5
-- name    : P2M_Formalism_BasicNotions_Examples__even_card_Tau_c0ec622ab4c5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:41.820439+00:00
-- url     : https://prove2.me/theorems/31dda8e0-7af6-5715-bd37-cf507eeb228f
-- title:
--   P2 M Formalism Basic Notions Examples  even card Tau c0ec622ab4c5: P2 M Formalism Basic Notions Examples  even card Tau c0ec622ab4c5
-- statement:
--   The P2 M Formalism Basic Notions Examples  even card Tau c0ec622ab4c5 construction uses the P2 M Formalism Basic Notions Examples  even card Tau c0ec622ab4c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L175-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L175-L178

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_93.hex_57.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDetCore
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions
variable {R : Ranks} (H : Host R) {Tau : Type} [Fintype Tau] (eTau : Tau ≃ ↥(R.Psi))

theorem P2M_Formalism_BasicNotions_Examples__even_card_Tau_c0ec622ab4c5 {R : Ranks} {Tau : Type} [Fintype Tau] (eTau : Tau ≃ ↥(R.Psi)) :
    Even (Fintype.card Tau) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«even_card_Tau» := P2M_Formalism_BasicNotions_Examples__even_card_Tau_c0ec622ab4c5
