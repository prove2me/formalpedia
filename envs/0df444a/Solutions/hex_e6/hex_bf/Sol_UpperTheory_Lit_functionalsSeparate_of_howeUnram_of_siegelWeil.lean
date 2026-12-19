-- Prove2me | solution 1 for UpperTheory.Lit.functionalsSeparate_of_howeUnram_of_siegelWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T03:19:24.774845+00:00
-- url     : https://prove2.me/submissions/ee7252e6-c27d-4c41-b1e2-2c296f8d12d1

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_84.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_RealBranch
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_80.hex_8c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_RealFunctionalsSeparateOfHypothesis
import Definitions.hex_56.hex_d0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_FunctionalsSeparateOfHoweUnramOfSiegelWeil
import Theorems.hex_66.hex_5a.Thm_UpperTheory_Lit_realInputE_holds
import Theorems.hex_9c.hex_45.Thm_UpperTheory_Lit_real_functionals_separate_of_hypothesis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit
namespace UpperTheory.Lit
theorem _root_.solution (P : _root_.GlobalTheory.FunPr.ThetaLocalInputs) (hH : GlobalTheory.Hk3.HoweUnram)
    (hSW : GlobalTheory.Published.SiegelWeilUnitaryConvergent) : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.FunctionalsSeparate :=
  _root_.UpperTheory.Lit.real_functionals_separate_of_hypothesis P hH hSW realInputE_holds
end UpperTheory.Lit
