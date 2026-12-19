-- Prove2me | solution 1 for UpperTheory.Lit.bessel_separate_of_step_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:30:11.784693+00:00
-- url     : https://prove2.me/submissions/69823576-c965-46cb-ac8d-a935d4546ab9

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_6d.hex_b8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_Separate
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_3b.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaLiftsSeparateOfSeparatingData
import Definitions.hex_43.hex_e3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BesselSeparate
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_aa.hex_a2.Thm_GlobalTheory_T_dualCoefSpace_isTensorOverRealPlaces
import Theorems.hex_1c.hex_1d.Thm_GlobalTheory_T_theta_lifts_separate_points
import Theorems.hex_23.hex_07.Thm_UpperTheory_Lit_Bur_separate_of_burGapPos
import Theorems.hex_a0.hex_53.Thm_UpperTheory_Lit_burGapPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit
open GlobalTheory.SepRows
namespace UpperTheory.Lit
theorem _root_.solution (P : _root_.GlobalTheory.FunPr.ThetaLocalInputs) (hT : RowTower) :
    SizeGap → GoodRows → RowConv → WeakSep → GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.FunctionalsSeparate :=
  Bur.separate_of_burGapPos burGapPos GlobalTheory.T.dualCoefSpace_isTensorOverRealPlaces (_root_.GlobalTheory.T.theta_lifts_separate_points P) hT
end UpperTheory.Lit
