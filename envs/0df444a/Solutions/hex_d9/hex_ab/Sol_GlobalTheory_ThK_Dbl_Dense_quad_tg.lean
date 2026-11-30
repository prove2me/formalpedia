-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Dense.quad_tg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:19:48.851587+00:00
-- url     : https://prove2.me/submissions/8a695594-727d-4f97-885f-a08c4701cdfb

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_EqZeroOfMoments
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_72.hex_df.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchwartzFunctionalEqZeroOfDense
import Theorems.hex_62.hex_85.Thm_PositivityTheory_ThKOwn_eq_zero_PG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open PositivityTheory.ThKOwn (polE eq_zero_PG)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.ThK.Dbl.Dense
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E ≃L[ℝ] V)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : (fun x => Q (L x) (L x)).HasTemperateGrowth := by
  have hL : (fun x => L x).HasTemperateGrowth := (L : E →L[ℝ] V).hasTemperateGrowth
  exact (Q.toContinuousBilinearMap).bilinear_hasTemperateGrowth hL hL
end GlobalTheory.ThK.Dbl.Dense
