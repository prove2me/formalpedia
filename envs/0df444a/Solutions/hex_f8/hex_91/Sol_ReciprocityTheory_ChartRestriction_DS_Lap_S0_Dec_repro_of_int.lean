-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec.repro_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:55:54.367652+00:00
-- url     : https://prove2.me/submissions/18858ac9-9640-422f-bb9d-b30748b77797

import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
import Theorems.hex_54.hex_3d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_joint_integrable
import Theorems.hex_7a.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Core_repro_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
theorem _root_.solution (hIG : IntGStatement) (hIS : IntSStatement) : ReproStatement := by
  intro k r H _ _ _ σ w d a C Vp _ _ _ π z c μG μW μN hσ hw hF hdec ha hz hT hπ hG hW hN x₀ hx₀ ξ x hx
  exact Core.repro_core k r H σ w d Vp (Formalism.MainNotions.S.psiGen k r z c) π z μG μW μN x₀ x ξ hσ hw hF hG hW hN hx₀ hx
    (joint_integrable hIG hIS k r H σ w d a C Vp π z c μG μW μN hσ hw hF hdec ha hz hT hπ hG hW hN
      x₀ hx₀ ξ x hx)
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
