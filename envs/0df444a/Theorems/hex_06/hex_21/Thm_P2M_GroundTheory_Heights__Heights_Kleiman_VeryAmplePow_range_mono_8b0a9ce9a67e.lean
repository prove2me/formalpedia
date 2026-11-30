-- Prove2me | Theorems.hex_06.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_range_mono_8b0a9ce9a67e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_range_mono_8b0a9ce9a67e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:43:20.297271+00:00
-- url     : https://prove2.me/theorems/06212bf4-c1d4-5035-b270-7a3515ffa4b0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow range mono 8b0a9ce9a67e: P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow range mono 8b0a9ce9a67e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow range mono 8b0a9ce9a67e construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow range mono 8b0a9ce9a67e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean#L21-L30

import Mathlib
import Definitions.hex_1e.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmplePowSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_d3.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmplePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_range_mono_8b0a9ce9a67e {r j : ℕ} (h : Fin (r + 1) → Ω) :
    Set.range (mono (j := j) h) = Set.range h ^ j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmplePow».«range_mono» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_range_mono_8b0a9ce9a67e
