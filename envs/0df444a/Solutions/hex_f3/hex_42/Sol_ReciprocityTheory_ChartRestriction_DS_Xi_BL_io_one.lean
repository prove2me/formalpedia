-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.BL.io_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:34:12.506055+00:00
-- url     : https://prove2.me/submissions/8d9e7a91-d0b4-4b14-a9d9-d600dc21550e

import Definitions.hex_84.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_InductiveHeisenbergInputs
import Definitions.hex_62.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_MatExtBvec
import Theorems.hex_91.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_mat_ext_bvec
import Theorems.hex_0b.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_exists_sh
import Theorems.hex_13.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_io_bvec_out
import Theorems.hex_bd.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_bvec_lv
import Theorems.hex_e1.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_io_bvec_sh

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
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Xi.BL
variable {k r' : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Xi.BL
theorem _root_.solution : ιLev k 1 r' (1 : Mat k r') = 1 := by
  apply mat_ext_bvec; intro q
  rw [Matrix.one_mulVec]
  by_cases hq : 1 ≤ q.val ∧ q.val < 2 * r' + k + 1 + 1
  · obtain ⟨q', rfl⟩ := exists_sh q hq
    rw [io_bvec_sh, Matrix.one_mulVec, bvec_lv]
  · rw [io_bvec_out _ _ (by omega)]
end ReciprocityTheory.ChartRestriction.DS.Xi.BL
