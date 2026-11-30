-- Prove2me | Theorems.hex_21.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_proof_ae249fc8f175
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_proof_ae249fc8f175
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T09:35:49.416052+00:00
-- url     : https://prove2.me/theorems/21781dd9-b539-4e31-8af5-c45c89492af0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample ZFamily proof ae249fc8f175: P2 M Ground Theory Heights  Heights Kleiman Very Ample ZFamily proof ae249fc8f175
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample ZFamily proof ae249fc8f175 construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample ZFamily proof ae249fc8f175 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleZFamily.lean#L154-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleZFamily.lean#L154-L229

import Mathlib
import Definitions.hex_45.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleZFamilySt
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_0e.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZFamily
import Theorems.hex_67.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleAffineGen_proof_1c887bca4a14
import Theorems.hex_d3.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleTwistLocal_proof_820eda5b4c8e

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
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleZFamily
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  {r : ℕ} {h : Fin (r + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_proof_ae249fc8f175 : VeryAmpleZFamily.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmpleZFamily».«proof» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_proof_ae249fc8f175
