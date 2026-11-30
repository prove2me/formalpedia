-- Prove2me | Theorems.hex_35.hex_3a.Thm_P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d
-- name    : P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:25:39.708703+00:00
-- url     : https://prove2.me/theorems/353a39e2-c2ea-452d-93d8-c2f3b27078d5
-- title:
--   P2 M Formalism Fourier Decay Alt P Normal Form Relations c  9bf82722a61d: P2 M Formalism Fourier Decay Alt P Normal Form Relations c  9bf82722a61d
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Normal Form Relations c  9bf82722a61d construction uses the P2 M Formalism Fourier Decay Alt P Normal Form Relations c  9bf82722a61d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L59-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L59-L59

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
omit [StarRing A]
variable (L : LevelData A r)

theorem P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d : L.ζ ∈ Subring.closure L.fns := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NormalFormRelations».«cζ» := P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_c__9bf82722a61d
