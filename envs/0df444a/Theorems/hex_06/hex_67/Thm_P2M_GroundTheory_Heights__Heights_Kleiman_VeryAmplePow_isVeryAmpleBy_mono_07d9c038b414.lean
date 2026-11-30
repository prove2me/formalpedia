-- Prove2me | Theorems.hex_06.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_isVeryAmpleBy_mono_07d9c038b414
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_isVeryAmpleBy_mono_07d9c038b414
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:43:17.780849+00:00
-- url     : https://prove2.me/theorems/0667b545-4eae-5165-a998-9f574a717756
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow is Very Ample By mono 07d9c038b414: P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow is Very Ample By mono 07d9c038b414
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow is Very Ample By mono 07d9c038b414 construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow is Very Ample By mono 07d9c038b414 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean#L56-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean#L56-L126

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_isVeryAmpleBy_mono_07d9c038b414 {H : SubSystem S x Ω} {r j : ℕ} {h : Fin (r + 1) → Ω}
    (hv : IsVeryAmpleBy H h) {m : ℕ} (E : (Fin (j + 1) → Fin (r + 1)) ≃ Fin (m + 1)) :
    IsVeryAmpleBy (H.pow (j + 1)) (fun k => mono h (E.symm k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmplePow».«isVeryAmpleBy_mono» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_isVeryAmpleBy_mono_07d9c038b414
