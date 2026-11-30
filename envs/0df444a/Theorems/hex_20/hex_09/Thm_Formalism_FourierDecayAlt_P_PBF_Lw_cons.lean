-- Prove2me | Theorems.hex_20.hex_09.Thm_Formalism_FourierDecayAlt_P_PBF_Lw_cons
-- name    : Formalism.FourierDecayAlt.P.PBF.Lw_cons
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:36:21.349856+00:00
-- url     : https://prove2.me/theorems/2009d366-b3ac-5954-8cbe-4f8d83102d5b
-- title:
--   PBF: Lw cons
-- statement:
--   The PBF construction uses the Lw cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L461-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L461-L464

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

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

theorem Formalism.FourierDecayAlt.P.PBF.Lw_cons (y : ℝ) (ys : List ℝ) (w : List C.Letter) :
    Lw (y :: ys) w = (⟨true, 0, (y : ℂ)⟩ : Letter ℂ (Fin ((KB.plusW ys w).length + 1))) :: (Lw ys w).map upL := by sorry
