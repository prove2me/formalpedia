-- Prove2me | Theorems.hex_1f.hex_d0.Thm_Formalism_FourierDecayAlt_P_PBF_blockMulVec_liftM
-- name    : Formalism.FourierDecayAlt.P.PBF.blockMulVec_liftM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:49:35.772124+00:00
-- url     : https://prove2.me/theorems/1fd01cf1-eb42-5e90-82b9-03b4041185a0
-- title:
--   PBF: block Mul Vec lift M
-- statement:
--   The PBF construction uses the block Mul Vec lift M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L348-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L348-L359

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

theorem Formalism.FourierDecayAlt.P.PBF.blockMulVec_liftM (M : SlopeTestRemainingChoices (Fin n) (Q.Pr V)) (X : Ix (Fin (n + 1)) → V) (i : Fin 2) (e : Ix (Fin n)) :
    actP (liftM M) X (Fin.cons i e) = actP M (fun e' => X (Fin.cons i e')) e := by sorry
