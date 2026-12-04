-- Prove2me | Theorems.hex_19.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBN_io_mul_apply
-- name    : Formalism.FourierDecayAlt.P.PBN.io_mul_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:53:56.852409+00:00
-- url     : https://prove2.me/theorems/191d3b46-b759-567a-8b04-dd2645cc641a
-- title:
--   PBN: io mul apply
-- statement:
--   The PBN construction uses the io mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellAction.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellAction.lean#L35-L37

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_2b.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniRightIntegral
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_5b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellAction
import Theorems.hex_b8.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx3_F_io_mul_apply
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_Wd7_io_mul_apply
import Theorems.hex_a9.hex_91.Thm_Formalism_FourierDecayAlt_P_Wd8_io_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.PBF
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {n r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBN.io_mul_apply {S : Type} [Fintype S] [DecidableEq S] (x : A) (N : SlopeTestRemainingChoices S A) (z m : Ix S) :
    (io x * N : SlopeTestRemainingChoices S A) z m = x * N z m := by sorry
