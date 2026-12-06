-- Prove2me | solution 2 for GlobalTheory.PsCo.Pc3.uFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:47:09.557572+00:00
-- url     : https://prove2.me/submissions/e8ba00ff-78df-481d-be9e-03788bc97a39

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_9f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFinitenessOfReproducingPolynomialAveraginStatement
import Definitions.hex_d2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompactStatement
import Definitions.hex_38.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimStablePolyAveragesWeightsStatement
import Definitions.hex_cd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoeffVectorsLieInFiniteDimensionalSmooth
import Theorems.hex_b8.hex_3e.Thm_GlobalTheory_T_exists_finiteDim_stable_polyAverages_weights
import Theorems.hex_5d.hex_c3.Thm_GlobalTheory_T_exists_reproducingPolynomial_valueAtOne_maxCompact
import Theorems.hex_88.hex_f8.Thm_GlobalTheory_T_uniformFiniteness_of_reproducingPolynomial_averaging


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
namespace GlobalTheory.PsCo.Pc3
theorem _root_.solution : UFin := GlobalTheory.T.uniformFiniteness_of_reproducingPolynomial_averaging GlobalTheory.T.exists_reproducingPolynomial_valueAtOne_maxCompact GlobalTheory.T.exists_finiteDim_stable_polyAverages_weights
end GlobalTheory.PsCo.Pc3
