-- Prove2me | Theorems.hex_3d.hex_6d.Thm_Formalism_FourierDecayAlt_P_PBF_sub_blockMulVec
-- name    : Formalism.FourierDecayAlt.P.PBF.sub_blockMulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:36:36.835235+00:00
-- url     : https://prove2.me/theorems/3d6d3f0a-dda9-5d69-aafa-7555163e9431
-- title:
--   PBF: sub block Mul Vec
-- statement:
--   The PBF construction uses the sub block Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L344-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L344-L346

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem Formalism.FourierDecayAlt.P.PBF.sub_blockMulVec {S : Type} [Fintype S] [DecidableEq S] (M N : SlopeTestRemainingChoices S (Q.Pr V)) (X : Ix S → V) :
    actP (M - N) X = actP M X - actP N X := by sorry
