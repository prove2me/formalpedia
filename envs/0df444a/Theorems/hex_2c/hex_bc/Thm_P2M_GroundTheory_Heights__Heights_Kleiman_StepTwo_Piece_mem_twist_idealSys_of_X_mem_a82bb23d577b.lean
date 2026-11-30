-- Prove2me | Theorems.hex_2c.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_twist_idealSys_of_X_mem_a82bb23d577b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_twist_idealSys_of_X_mem_a82bb23d577b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:43.37488+00:00
-- url     : https://prove2.me/theorems/2cbc4031-9aa8-50ea-bcc7-d3c9ed19d128
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mem twist ideal Sys of X mem a82bb23d577b: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mem twist ideal Sys of X mem a82bb23d57
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mem twist ideal Sys of X mem a82bb23d577b construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mem twist ideal Sys of X mem a82bb23d577b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L117-L120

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_twist_idealSys_of_X_mem_a82bb23d577b (F : SubSystem S x Ω) {pp : Ideal (Poly S N)} (I : Chart x)
    {j : Fin (N + 1)} (hj : j ∈ I.1) (hX : (X j : Poly S N) ∈ pp) {q : Ω} (hq : q ∈ F.sub I) :
    q ∈ (F.twist (idealSys x pp)).sub I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«mem_twist_idealSys_of_X_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_twist_idealSys_of_X_mem_a82bb23d577b
