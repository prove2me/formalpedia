-- Prove2me | Theorems.hex_2c.hex_2d.Thm_GlobalTheory_FractionRingRootRange_isAlgClosed_fractionRing
-- name    : GlobalTheory.FractionRingRootRange.isAlgClosed_fractionRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:25:03.141168+00:00
-- url     : https://prove2.me/theorems/2c2db018-b748-50cb-8bc8-b076c654e467
-- title:
--   Fraction Ring Root Range: is Alg Closed fraction Ring
-- statement:
--   The Fraction Ring Root Range construction uses the is Alg Closed fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRing.lean#L33-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRing.lean#L33-L78

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FractionRingRootRange

theorem GlobalTheory.FractionRingRootRange.isAlgClosed_fractionRing (A : Type) [CommRing A] [IsDomain A] (h : GlobalTheory.EtC.AIC A) :
    IsAlgClosed (FractionRing A) := by sorry
