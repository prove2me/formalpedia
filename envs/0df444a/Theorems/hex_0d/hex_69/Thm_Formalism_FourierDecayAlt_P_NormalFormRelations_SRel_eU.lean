-- Prove2me | Theorems.hex_0d.hex_69.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_eU
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.eU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:02:00.555788+00:00
-- url     : https://prove2.me/theorems/0d6995c0-7a75-4d86-bfcb-b79273e2a446
-- title:
--   SRel: e U
-- statement:
--   The SRel construction uses the e U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieAlg.lean#L84-L85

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
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.SRel.eU (a : S) (i j : Fin 2) : (R.mat (Ix S)).r (Wd.eU a i j) (Wd.eU a i j) := by sorry
