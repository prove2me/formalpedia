-- Prove2me | Theorems.hex_0d.hex_76.Thm_GlobalTheory_IntegralFractionLift_isIntegral_map
-- name    : GlobalTheory.IntegralFractionLift.isIntegral_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:06:58.3133+00:00
-- url     : https://prove2.me/theorems/0d76a488-793f-500a-8a3d-e7ca6fbfb735
-- title:
--   Integral Fraction Lift: is Integral map
-- statement:
--   The Integral Fraction Lift construction uses the is Integral map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForall.lean#L138-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForall.lean#L138-L142

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory GlobalTheory.IntegralFractionLift
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω)

theorem GlobalTheory.IntegralFractionLift.isIntegral_map (s : Ω →+* Ω) (t : L →+* L) (hst : ∀ y, s (algebraMap L Ω y) = algebraMap L Ω (t y))
    (ht : ∀ y ∈ below L V, t y ∈ below L V) {x : Ω} (hx : IsIntegral (below L V) x) :
    IsIntegral (below L V) (s x) := by sorry
