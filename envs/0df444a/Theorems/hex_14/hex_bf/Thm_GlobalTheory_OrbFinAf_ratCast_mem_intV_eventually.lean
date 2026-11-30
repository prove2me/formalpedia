-- Prove2me | Theorems.hex_14.hex_bf.Thm_GlobalTheory_OrbFinAf_ratCast_mem_intV_eventually
-- name    : GlobalTheory.OrbFinAf.ratCast_mem_intV_eventually
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:45.415451+00:00
-- url     : https://prove2.me/theorems/14bf8e51-0c7d-576b-90fb-bf48785b5203
-- title:
--   Orb Fin Af: rat Cast mem int V eventually
-- statement:
--   The Orb Fin Af construction uses the rat Cast mem int V eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralTensorPointsSharpStableRing.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralTensorPointsSharpStableRing.lean#L8-L14

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.OrbFinAf

theorem GlobalTheory.OrbFinAf.ratCast_mem_intV_eventually (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)),
      algebraMap ℚ (Qv v) q ∈ v.1.adicCompletionIntegers ℚ := by sorry
