-- Prove2me | solution 1 for Formalism.L2.SG.RowsConc.diagonal_contribution_of_equal_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:59:41.365626+00:00
-- url     : https://prove2.me/submissions/0c104d22-0097-4d9e-8627-b1772570ce4a

import Mathlib
import Definitions.hex_8e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCL
import Definitions.hex_3a.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FullExistsTiedHolds
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Theorems.hex_95.hex_56.Thm_Formalism_L2_SG_RowsConc_normExpSatTied_holds
import Theorems.hex_bd.hex_54.Thm_Formalism_L2_SG_RowsConc_idOneC_holds
import Theorems.hex_2b.hex_4f.Thm_Formalism_FourierDecayAlt_P_equal_index
import Theorems.hex_56.hex_5a.Thm_Formalism_FourierDecayAlt_P_pair_bound_abstract
import Theorems.hex_35.hex_7f.Thm_Formalism_FourierDecayAlt_P_pair_split_alt
import Theorems.hex_bd.hex_43.Thm_Formalism_FourierDecayAlt_P_price_of_index
import Theorems.hex_db.hex_34.Thm_Formalism_FourierDecayAlt_P_subfamilyAlt
import Theorems.hex_70.hex_75.Thm_Formalism_L2_SG_Closed_TermsGGBound_holds
import Theorems.hex_22.hex_99.Thm_Formalism_L2_SG_Pf_diagNumC_holds
import Theorems.hex_67.hex_60.Thm_Formalism_L2_SG_RowsConc_diagCL_of_rows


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsConc
namespace Formalism.L2.SG.RowsConc
theorem _root_.solution (hNG : RowNGC) (hM : RowMainEqC) : DiagCL := by
  exact diagCL_of_rows Formalism.FourierDecayAlt.P.pair_bound_abstract Formalism.FourierDecayAlt.P.price_of_index
    Formalism.FourierDecayAlt.P.equal_index Formalism.FourierDecayAlt.P.pair_split_alt Formalism.FourierDecayAlt.P.subfamilyAlt
    Formalism.L2.SG.Closed.TermsGGBound_holds normExpSatTied_holds
    (fun D X Y u u' _ => Formalism.L2.SG.Pf.SatGram.corankPos_tO (X := X) (Y := Y) u u') idOneC_holds hNG hM
    Formalism.L2.SG.Pf.diagNumC_holds
end Formalism.L2.SG.RowsConc
