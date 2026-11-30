-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.gN_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:40:21.729133+00:00
-- url     : https://prove2.me/submissions/9c2d9450-e7f4-4869-bd59-30c95dee5d12

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Theorems.hex_b4.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_inv_mul
import Theorems.hex_29.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_mul_le
import Theorems.hex_6d.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_nonneg
import Theorems.hex_13.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_one_pos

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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution {g : Mat k r} (hg : g ∈ GV k r) : 0 < gN g := by
  have h1 := gN_mul_le g⁻¹ g
  rw [gv_inv_mul hg] at h1
  rcases (gN_nonneg g).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h, mul_zero] at h1
    linarith [gN_one_pos (k := k) (r := r)]
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
