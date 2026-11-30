-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.cJ_sinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:43:37.13438+00:00
-- url     : https://prove2.me/submissions/1fabfcbb-15b3-4634-8af6-c2d5833d3906

import Definitions.hex_4b.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HaarRightStatement
import Definitions.hex_be.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HasDerivAtExp
import Definitions.hex_31.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TMapSpec
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Definitions.hex_33.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPA
import Theorems.hex_a8.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_cJ_transport
import Theorems.hex_40.hex_16.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_UH
import Theorems.hex_f4.hex_72.Thm_Formalism_FourierDecayAlt_P_B2x7_herm_UH
import Theorems.hex_ac.hex_f3.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_UH
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_8b.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_herm_UH
import Theorems.hex_33.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_s_fix
import Theorems.hex_a8.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
theorem _root_.solution (ε : Fin (2 * r + k + 1) → Bool) (P : Mat k r)
    (hP : Pᴴ * Formalism.REAL.Jm ε * P = Formalism.QuantumDeterminants.Hpk k r) (z y : Fin (2 * r + k + 1) → ℂ) (s x : Mat k r)
    (hs : s ∈ Formalism.QuantumDeterminants.Sset k r z) :
    cJ ε (xJ P z) y (P * (s * x) * P⁻¹) = cJ ε (xJ P z) y (P * x * P⁻¹) := by
  obtain ⟨hsU, hsx⟩ := ExponentialSlopeDerivatives.s_fix k r z s hs
  have hsU' : sᴴ * Formalism.QuantumDeterminants.Hpk k r * s = Formalism.QuantumDeterminants.Hpk k r := hsU
  unfold xJ
  rw [cJ_transport ε P hP, cJ_transport ε P hP, ← Matrix.mulVec_mulVec]
  have := ExponentialSlopeDerivatives.herm_UH hsU' (xOne k r z) (x *ᵥ (P⁻¹ *ᵥ y))
  rwa [hsx] at this
end ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
