-- Prove2me | Theorems.hex_41.hex_a1.Thm_P2M_Formalism_BasicNotions_Examples__relDetExample_mul_f4d469addcea
-- name    : P2M_Formalism_BasicNotions_Examples__relDetExample_mul_f4d469addcea
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:01:50.9998+00:00
-- url     : https://prove2.me/theorems/41a1547d-75aa-55d6-9cb1-68784eab128b
-- title:
--   P2 M Formalism Basic Notions Examples  rel Det Example mul f4d469addcea: P2 M Formalism Basic Notions Examples  rel Det Example mul f4d469addcea
-- statement:
--   The P2 M Formalism Basic Notions Examples  rel Det Example mul f4d469addcea construction uses the P2 M Formalism Basic Notions Examples  rel Det Example mul f4d469addcea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L196-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L196-L199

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

theorem P2M_Formalism_BasicNotions_Examples__relDetExample_mul_f4d469addcea : letI := H.cmStar; ∀ N L L' L'',
    relDetExample H eTau N L L' * relDetExample H eTau N L' L'' = relDetExample H eTau N L L'' := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«relDetExample_mul» := P2M_Formalism_BasicNotions_Examples__relDetExample_mul_f4d469addcea
