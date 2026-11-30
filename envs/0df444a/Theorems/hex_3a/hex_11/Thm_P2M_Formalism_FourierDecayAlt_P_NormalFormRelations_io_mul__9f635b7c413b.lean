-- Prove2me | Theorems.hex_3a.hex_11.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_mul__9f635b7c413b
-- name    : P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_mul__9f635b7c413b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:00:01.29344+00:00
-- url     : https://prove2.me/theorems/3a11c611-0af2-5de2-9e08-95ca8d95ab83
-- title:
--   P2 M Formalism Fourier Decay Alt P Normal Form Relations io mul  9f635b7c413b: P2 M Formalism Fourier Decay Alt P Normal Form Relations io mul  9f635b7c413b
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Normal Form Relations io mul  9f635b7c413b construction uses the P2 M Formalism Fourier Decay Alt P Normal Form Relations io mul  9f635b7c413b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L379-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L379-L379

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
variable {S : Type} [Fintype S] [DecidableEq S]
omit [StarRing A] [Algebra ℂ A]

theorem P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_mul__9f635b7c413b (x y : A) : (io x : SlopeTestRemainingChoices S A) * io y = io (x * y) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NormalFormRelations».«io_mul'» := P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_io_mul__9f635b7c413b
