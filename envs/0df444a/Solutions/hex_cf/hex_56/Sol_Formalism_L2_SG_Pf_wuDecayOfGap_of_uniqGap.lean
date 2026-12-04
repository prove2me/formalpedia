-- Prove2me | solution 1 for Formalism.L2.SG.Pf.wuDecayOfGap_of_uniqGap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:10:22.711382+00:00
-- url     : https://prove2.me/submissions/cc124c81-7005-455c-a609-464fefb8eec1

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_7f.hex_71.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocalUniquenessReduction
import Definitions.hex_ce.hex_0e.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocScalar
import Definitions.hex_f6.hex_21.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_WuFinal
import Theorems.hex_0f.hex_e5.Thm_Formalism_L2_SG_Closed_BM_BesselNVGap_holds
import Theorems.hex_93.hex_67.Thm_Formalism_L2_SG_Closed_BM_CoefWeightedLoc_holds
import Theorems.hex_d7.hex_2c.Thm_Formalism_L2_SG_Closed_BM_NUnimodLoc_holds
import Theorems.hex_2a.hex_8f.Thm_Formalism_L2_SG_Closed_BM_QuotProdK_holds
import Theorems.hex_80.hex_ca.Thm_Formalism_L2_SG_Closed_BM_WlocExists_holds
import Theorems.hex_64.hex_e5.Thm_Formalism_L2_SG_Pf_WuDec_BM_wuDecay_gap
import Theorems.hex_0d.hex_2c.Thm_Formalism_L2_SG_Pf_WuDec_LS_local_scalar_reduction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Closed.BM
namespace Formalism.L2.SG.Pf
theorem _root_.solution (h : CompanionTheory.Lime.BM.UniqGap) : WuDecayOfGap :=
  WuDec.BM.wuDecay_gap h BesselNVGap_holds CoefWeightedLoc_holds WlocExists_holds QuotProdK_holds NUnimodLoc_holds
    WuDec.LS.local_scalar_reduction
end Formalism.L2.SG.Pf
