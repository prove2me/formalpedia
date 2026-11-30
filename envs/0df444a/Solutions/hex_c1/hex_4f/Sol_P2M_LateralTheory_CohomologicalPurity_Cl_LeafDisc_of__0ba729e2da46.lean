-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_Cl_LeafDisc_of__0ba729e2da46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:10:36.978133+00:00
-- url     : https://prove2.me/submissions/5f2cf27f-0f55-4829-9e0e-c46579dd1205

import Definitions.hex_f1.hex_7a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscPf
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_6c.hex_bc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscNrmPf
import Theorems.hex_c2.hex_8f.Thm_LateralTheory_CohomologicalPurity_Cl_etale_discrete_presheaf_cocycle_normalization_holds
import Theorems.hex_d1.hex_37.Thm_LateralTheory_CohomologicalPurity_Cl_LeafDisc_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution : LeafDisc := LeafDisc_of etale_discrete_presheaf_cocycle_normalization_holds
end LateralTheory.CohomologicalPurity.Cl
