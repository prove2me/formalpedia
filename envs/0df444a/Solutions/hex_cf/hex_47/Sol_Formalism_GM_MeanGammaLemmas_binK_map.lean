-- Prove2me | solution 1 for Formalism.GM.MeanGammaLemmas.binK_map
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:22:03.589269+00:00
-- url     : https://prove2.me/submissions/88c2713f-bc5c-4ee5-8c01-bff6caaeccc2

import Definitions.hex_df.hex_dd.Def_Formalism_MahlerMeasure_StatementTM
import Definitions.hex_03.hex_f9.Def_Formalism_MahlerMeasure_GamInt
import Definitions.hex_50.hex_d9.Def_Formalism_MahlerMeasure_LegendreDigits
import Definitions.hex_f6.hex_bc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_MeanGam
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply



set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.MeanGammaLemmas
open Polynomial Finset
namespace Formalism.GM.MeanGammaLemmas
theorem _root_.solution (F L : Type) [Field F] [Field L] (φ : F →+* L) (k : ℕ) :
    (binK F k).map φ = binK L k := by
  simp only [binK, Polynomial.map_mul, Polynomial.map_C, map_inv₀, map_natCast, descPochhammer_map]
end Formalism.GM.MeanGammaLemmas
