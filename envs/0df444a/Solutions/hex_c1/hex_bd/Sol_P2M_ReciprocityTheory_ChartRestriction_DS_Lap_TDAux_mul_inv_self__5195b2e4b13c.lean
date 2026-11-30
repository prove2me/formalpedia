-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_mul_inv_self__5195b2e4b13c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:09:21.386931+00:00
-- url     : https://prove2.me/submissions/d7abe348-fd1d-4f92-bdaa-1c4ca0208aaf

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Theorems.hex_7f.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_inv_eq
import Theorems.hex_40.hex_6e.Thm_Formalism_REAL_indefinite_unitary_inv_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution {x : Mat k r} (hx : Formalism.REAL.inUJ ε x) : x * x⁻¹ = 1 := by
  rw [inv_eq hx]; exact (Formalism.REAL.indefinite_unitary_inv_closed _ ε x hx).1
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
