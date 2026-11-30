-- Prove2me | Theorems.hex_2a.hex_2c.Thm_GlobalTheory_OrbFinAf_eq_sum_tmul
-- name    : GlobalTheory.OrbFinAf.eq_sum_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:09:48.936115+00:00
-- url     : https://prove2.me/theorems/2a2cc3d0-27da-5aae-a638-08b6ec31ef0d
-- title:
--   Orb Fin Af: eq sum tmul
-- statement:
--   The Orb Fin Af construction uses the eq sum tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralTensorPointsSharpStableRing.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralTensorPointsSharpStableRing.lean#L22-L26

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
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
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.OrbFinAf.eq_sum_tmul (G : HTGroup p) (v : AwayP p) (y : Qv v ⊗[ℚ] G.C) :
    y = ∑ i, (basV G v).repr y i ⊗ₜ (Module.finBasis ℚ G.C i) := by sorry
