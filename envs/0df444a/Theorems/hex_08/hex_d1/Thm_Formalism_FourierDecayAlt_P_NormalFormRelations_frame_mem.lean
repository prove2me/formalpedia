-- Prove2me | Theorems.hex_08.hex_d1.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_frame_mem
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.frame_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:37:46.383357+00:00
-- url     : https://prove2.me/theorems/08d182bc-8373-5d63-9504-fc813cc5044f
-- title:
--   Normal Form Relations: frame mem
-- statement:
--   The Normal Form Relations construction uses the frame mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L319-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L319-L357

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A} (H : NFHypA L st B K)
include H
omit [StarModule ℂ A]

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.frame_mem (w : List (Letter ℂ S)) :
    (∀ Y i j, (ofWord L st w).x Y i j ∈ K) ∧ (∀ Y i j, (ofWord L st w).xi Y i j ∈ K) ∧
    (∀ i j, (ofWord L st w).c i j ∈ K) ∧ (∀ i j, (ofWord L st w).ci i j ∈ K) ∧
    ∀ Y i j, (ofWord L st w).ee Y i j ∈ B := by sorry
