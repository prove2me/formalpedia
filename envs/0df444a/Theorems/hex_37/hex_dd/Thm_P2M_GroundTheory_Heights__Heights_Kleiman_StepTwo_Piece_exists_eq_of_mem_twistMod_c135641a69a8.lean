-- Prove2me | Theorems.hex_37.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_eq_of_mem_twistMod_c135641a69a8
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_eq_of_mem_twistMod_c135641a69a8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:17:00.177065+00:00
-- url     : https://prove2.me/theorems/37dda2ce-4b68-5106-ae65-f5a12f8533d5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists eq of mem twist Mod c135641a69a8: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists eq of mem twist Mod c135641a69a8
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists eq of mem twist Mod c135641a69a8 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece exists eq of mem twist Mod c135641a69a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L81-L85

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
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
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_eq_of_mem_twistMod_c135641a69a8 (I : Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1) {k : ℤ} {z : Ω}
    (hz : z ∈ twistMod S x k I) : ∃ b : chartRing S x I, z = (b : Ω) * x i ^ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«exists_eq_of_mem_twistMod» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_eq_of_mem_twistMod_c135641a69a8
