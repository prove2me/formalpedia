-- Prove2me | solution 1 for Formalism.L2.SG.RowsPos.kernel_diagonal_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:37:42.756487+00:00
-- url     : https://prove2.me/submissions/c987bcdd-98b0-4699-9d77-115e1ef740ff

import Mathlib
import Definitions.hex_b1.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanDiagonalOfType
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Definitions.hex_3a.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairsDegCutCOfSteps
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Theorems.hex_ed.hex_02.Thm_Formalism_L2_SG_RowsPos_pairs_degree_bound
import Theorems.hex_59.hex_2f.Thm_Formalism_L2_SG_RowsPos_diagonalBound_pos_of_degreeCutoff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_4f.Thm_Formalism_FourierDecayAlt_P_equal_index
import Theorems.hex_35.hex_7f.Thm_Formalism_FourierDecayAlt_P_pair_split_alt
import Theorems.hex_bd.hex_43.Thm_Formalism_FourierDecayAlt_P_price_of_index
import Theorems.hex_db.hex_34.Thm_Formalism_FourierDecayAlt_P_subfamilyAlt
import Theorems.hex_02.hex_b0.Thm_Formalism_L2_SG_Closed_FoldOKC_outright
import Theorems.hex_b1.hex_fb.Thm_Formalism_L2_SG_Closed_OOIntAllC_outright
import Theorems.hex_70.hex_75.Thm_Formalism_L2_SG_Closed_TermsGGBound_holds
import Theorems.hex_63.hex_09.Thm_Formalism_L2_SG_KappaOffDiagonal_DelC_holds
import Theorems.hex_1e.hex_ab.Thm_Formalism_L2_SG_KappaOffDiagonal_IrrVecC_holds
import Theorems.hex_73.hex_45.Thm_Formalism_L2_SG_KappaOffDiagonal_JPosC_holds
import Theorems.hex_f3.hex_78.Thm_Formalism_L2_SG_KappaOffDiagonal_PgLe_pgLeC_of
import Theorems.hex_27.hex_ed.Thm_Formalism_L2_SG_KappaOffDiagonal_corankPosC_holds
import Theorems.hex_ff.hex_44.Thm_Formalism_L2_SG_KappaOffDiagonal_cosetsC_holds
import Theorems.hex_17.hex_7c.Thm_Formalism_L2_SG_Pf_SatGramLoc_reduction_structure_holds
import Theorems.hex_57.hex_d1.Thm_Formalism_L2_SG_Pf_fundExistsC_holds
import Theorems.hex_f9.hex_05.Thm_Formalism_L2_SG_Pf_normExpDegC_holds
import Theorems.hex_8a.hex_e1.Thm_Formalism_L2_SG_Pf_splitPrimeLoc_holds
import Theorems.hex_f4.hex_bb.Thm_kappa_off_diagonal_dim_form_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsPos
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.RowsPos
theorem _root_.solution (hTy : TypeP) : KppDiagP :=
  diagonalBound_pos_of_degreeCutoff Formalism.FourierDecayAlt.P.price_of_index Formalism.FourierDecayAlt.P.equal_index
    Formalism.FourierDecayAlt.P.pair_split_alt Formalism.FourierDecayAlt.P.subfamilyAlt Formalism.L2.SG.Closed.TermsGGBound_holds
    Formalism.L2.SG.KappaOffDiagonal.corankPosC_holds Formalism.L2.SG.Pf.normExpDegC_holds
    (pairs_degree_bound Formalism.L2.SG.Closed.FoldOKC_outright Formalism.L2.SG.Pf.fundExistsC_holds
      Formalism.L2.SG.Closed.OOIntAllC_outright IrrVecC_holds JPosC_holds hTy DelC_holds cosetsC_holds kappa_off_diagonal_dim_form_C
      (PgLe.pgLeC_of Formalism.L2.SG.Pf.splitPrimeLoc_holds Formalism.L2.SG.Pf.SatGramLoc.reduction_structure_holds))
end Formalism.L2.SG.RowsPos
