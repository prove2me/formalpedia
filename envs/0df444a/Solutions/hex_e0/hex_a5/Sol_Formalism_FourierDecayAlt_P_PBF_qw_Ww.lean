-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.qw_Ww
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:43.978296+00:00
-- url     : https://prove2.me/submissions/82d32a33-ef70-4e6e-81b1-2efe8a15371e

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_87.hex_e5.Thm_Formalism_FourierDecayAlt_P_PBF_Ww_cons
import Theorems.hex_ae.hex_ae.Thm_Formalism_FourierDecayAlt_P_PBF_qw_map_reindex
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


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
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (q : ℂ → ℂ) (w : List C.Letter) : ∀ (ys : List ℝ) (Y : ℂ), qw q (Ww ys w) Y = qw q (D.positionted w) Y
  | [], Y => rfl
  | y :: ys, Y => by
    rw [Ww_cons]
    exact (qw_map_reindex q Fin.succ (Ww ys w) Y).trans (solution q w ys Y)
end Formalism.FourierDecayAlt.P.PBF
