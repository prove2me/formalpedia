-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_isOpen_dom_3785c1c9bd0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:19:00.000061+00:00
-- url     : https://prove2.me/submissions/0741bee9-8722-46a8-95d8-dbe26329253e

import Mathlib
import Definitions.hex_70.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSheetNoRatNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_be.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSheetNoRatNull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
theorem _root_.solution {U : Set (Fin d → ℂ)} {s : (Fin d → ℂ) → Fin n → ℂ} (q : MvPolynomial (Fin n) ℂ)
    (hU : IsOpen U) (hsd : DifferentiableOn ℂ s U) : IsOpen (U ∩ s ⁻¹' {x | eval x q ≠ 0}) :=
  hsd.continuousOn.isOpen_inter_preimage hU
    (isOpen_ne_fun (MvPolynomial.continuous_eval q) continuous_const)
end GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
