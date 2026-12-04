-- Prove2me | solution 1 for GlobalTheory.allClassesSt_of_landherr_of_hasseNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:49:25.03536+00:00
-- url     : https://prove2.me/submissions/631c3758-7dbd-4183-be41-57bf472521f2

import Mathlib
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_3b.hex_59.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__LandherrStIffLandherr_9fec213082f17e18
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_00.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AllClassesOccur
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientPrincipalTripleStatement
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCongrIffTraceFormsIsometricCm
import Definitions.hex_23.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AllClassesStOfLandherrOfHasseNorm
import Theorems.hex_c9.hex_ea.Thm_GlobalTheory_T_exists_heckeQuotient_principal_triple
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_11.hex_0a.Thm_GlobalTheory_all_classes_occur


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace GlobalTheory
theorem _root_.solution :
    GlobalTheory.Published.LandherrSt → GlobalTheory.Published.HasseNormSt → GlobalTheory.AllClassesSt :=
  fun hL hN => GlobalTheory.all_classes_occur hL hN GlobalTheory.abelianSchemeLaws_all.1 (GlobalTheory.T.exists_heckeQuotient_principal_triple GlobalTheory.abelianSchemeLaws_all.1)
end GlobalTheory
