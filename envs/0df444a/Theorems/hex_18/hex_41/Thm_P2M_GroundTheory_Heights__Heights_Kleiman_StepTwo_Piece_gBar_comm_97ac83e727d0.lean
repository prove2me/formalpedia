-- Prove2me | Theorems.hex_18.hex_41.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_comm_97ac83e727d0
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_comm_97ac83e727d0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:58.308482+00:00
-- url     : https://prove2.me/theorems/184145d9-b145-5760-ac92-134279775fea
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece g Bar comm 97ac83e727d0: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece g Bar comm 97ac83e727d0
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece g Bar comm 97ac83e727d0 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece g Bar comm 97ac83e727d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L487-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L487-L493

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
  (N₀ N₁ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} {pp : Ideal (Poly S N)} (Q : LineBundle S x)
  (c : ℤ)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_comm_97ac83e727d0 (hg : g ∈ N₁.piece e)
    (hiff : ∀ (f : Poly S N) (d : ℕ), f.IsHomogeneous d → (f ∈ pp ↔ aeval x f • g ∈ N₀.piece (e + d)))
    (I J : Chart x) (h : I.1 ⊆ J.1) (m) :
    gBar N₀ N₁ Q c hg hiff J (SubSystem.quotRes _ _ I J h m) =
      SubSystem.quotRes _ _ I J h (gBar N₀ N₁ Q c hg hiff I m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«gBar_comm» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_gBar_comm_97ac83e727d0
