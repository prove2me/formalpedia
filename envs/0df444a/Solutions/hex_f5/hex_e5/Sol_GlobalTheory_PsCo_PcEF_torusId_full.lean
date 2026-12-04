-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.torusId_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:04:22.325363+00:00
-- url     : https://prove2.me/submissions/ee99b368-7dbf-408e-a744-066dd02657e9

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_1e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSplitsCompactNoncompact
import Definitions.hex_e5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumShiftHolds
import Definitions.hex_cf.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylFormulaCompactTorusIdentityOfIngredients
import Theorems.hex_c0.hex_b1.Thm_GlobalTheory_PsCo_PcEF_weylFormulaCompactTorusIdentity_of_ingredients
import Theorems.hex_f8.hex_be.Thm_GlobalTheory_PsCo_PcEF_adjointDet_onCompactTorus
import Theorems.hex_ac.hex_b3.Thm_GlobalTheory_PsCo_PcEF_vandermonde_splits_compactNoncompact
import Theorems.hex_aa.hex_34.Thm_GlobalTheory_PsCo_PcEG_numShift_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
namespace GlobalTheory.PsCo.PcEF
theorem _root_.solution : TorusId := weylFormulaCompactTorusIdentity_of_ingredients vandermonde_splits_compactNoncompact adjointDet_onCompactTorus numShift_holds
end GlobalTheory.PsCo.PcEF
