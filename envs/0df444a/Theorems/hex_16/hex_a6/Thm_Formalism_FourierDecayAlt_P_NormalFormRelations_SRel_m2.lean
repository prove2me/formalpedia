-- Prove2me | Theorems.hex_16.hex_a6.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_m2
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.m2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:02:12.03764+00:00
-- url     : https://prove2.me/theorems/16a67993-cf7c-4ae3-9d8b-72a2401b9fc7
-- title:
--   SRel: m2
-- statement:
--   The SRel construction uses the m2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L77-L80

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
open Formalism.FourierDecayAlt.P.NormalFormRelations.SRel
variable {A A' : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Ring A'] [StarRing A'] [Algebra ℂ A'] (R : SRel A A')
variable {R}
variable (R)
variable {R}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.m2 {a b c d : A} {a' b' c' d' : A'} (ha : R.r a a') (hb : R.r b b') (hc : R.r c c') (hd : R.r d d') :
    (R.mat (Fin 2)).r !![a, b; c, d] !![a', b'; c', d'] := by sorry
