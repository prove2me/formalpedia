-- Prove2me | solution 1 for GlobalTheory.GenericProduct.oneGenericVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:57:02.913963+00:00
-- url     : https://prove2.me/submissions/4d808329-53e5-4d3c-a26e-7f9983241e66

import Mathlib
import Definitions.hex_54.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMultOneDimOf
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_1b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimParabolicInductionCuspidalEqOneStatement
import Definitions.hex_0a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneWhittakerVectorDimHolds
import Theorems.hex_dd.hex_37.Thm_GlobalTheory_T_whittakerSpaceDim_parabolicInduction_cuspidal_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GenericProduct
namespace GlobalTheory.GenericProduct
theorem _root_.solution : OneGenericVector := GlobalTheory.T.whittakerSpaceDim_parabolicInduction_cuspidal_eq_one
end GlobalTheory.GenericProduct
