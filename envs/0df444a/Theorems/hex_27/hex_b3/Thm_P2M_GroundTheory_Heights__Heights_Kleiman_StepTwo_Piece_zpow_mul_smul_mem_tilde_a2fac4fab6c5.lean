-- Prove2me | Theorems.hex_27.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_smul_mem_tilde_a2fac4fab6c5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_smul_mem_tilde_a2fac4fab6c5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:34:18.121113+00:00
-- url     : https://prove2.me/theorems/27b3f2f8-34e9-562b-a292-b352a1438d90
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece zpow mul smul mem tilde a2fac4fab6c5: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece zpow mul smul mem tilde a2fac4fab6c5
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece zpow mul smul mem tilde a2fac4fab6c5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece zpow mul smul mem tilde a2fac4fab6c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L183-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L183-L203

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
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
omit [IsScalarTower S Ω E]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_smul_mem_tilde_a2fac4fab6c5 (M : FinGradedSub (S := S) (x := x) E) (Q : SubSystem S x Ω) (I : Chart x)
    {i : Fin (N + 1)} (hi : i ∈ I.1) {c : ℤ} {q' : Ω} (hq' : ∀ a ∈ Q.sub I, q' * a ∈ chartRing S x I) {y : E}
    (hy : y ∈ ((M.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I) :
    (x i ^ (-c) * q') • y ∈ M.tilde 0 I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«zpow_mul_smul_mem_tilde» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_smul_mem_tilde_a2fac4fab6c5
