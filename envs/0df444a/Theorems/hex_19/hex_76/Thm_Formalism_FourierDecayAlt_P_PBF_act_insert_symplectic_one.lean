-- Prove2me | Theorems.hex_19.hex_76.Thm_Formalism_FourierDecayAlt_P_PBF_act_insert_symplectic_one
-- name    : Formalism.FourierDecayAlt.P.PBF.act_insert_symplectic_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:10:06.044073+00:00
-- url     : https://prove2.me/theorems/1976164c-deb2-4623-931b-fd3ae59f0227
-- title:
--   PBF: act insert symplectic one
-- statement:
--   The PBF construction uses the act insert symplectic one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L406-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L406-L410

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

theorem Formalism.FourierDecayAlt.P.PBF.act_insert_symplectic_one (W : Ix (Fin (n + 1)) → V) (e : Ix (Fin n)) :
    actP (ins (0 : Fin (n + 1)) (YangianSpanCharacter.T.J (SlopeTestRemainingChoices (Fin (n + 1)) (Q.Pr V)))) W (Fin.cons 1 e) = -W (Fin.cons 0 e) := by sorry
