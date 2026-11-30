-- Prove2me | solution 1 for WlocSk.HM.uwb_eq_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:09.789856+00:00
-- url     : https://prove2.me/submissions/2d51f715-06a9-4345-852c-75a07c1dfd0c

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_3a.hex_c0.Thm_WlocSk_HM_wI_midx
import Theorems.hex_eb.hex_a1.Thm_WlocSk_HM_emb_out_col
import Theorems.hex_b9.hex_84.Thm_WlocSk_HM_emb_out_row
import Theorems.hex_1d.hex_b9.Thm_WlocSk_HM_emb_mid
import Theorems.hex_31.hex_87.Thm_WlocSk_HM_uwb_col
import Theorems.hex_75.hex_ac.Thm_WlocSk_HM_uwb_row
import Theorems.hex_4c.hex_43.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mid
import Theorems.hex_0f.hex_c6.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_out_col
import Theorems.hex_f2.hex_31.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_out_row
import Theorems.hex_c9.hex_27.Thm_Formalism_FourierDecayAlt_P_B2x3_uwb_col
import Theorems.hex_59.hex_8c.Thm_Formalism_FourierDecayAlt_P_B2x3_uwb_row
import Theorems.hex_12.hex_2c.Thm_Formalism_FourierDecayAlt_P_B2x3_wI_midx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution {g : Mx k r} (hg : g ∈ UWb k r) : g = embWb k r (g.submatrix (wI k r) (wI k r)) := by
  ext i j
  by_cases hj : mid k r j
  · by_cases hi : mid k r i
    · rw [emb_mid _ i j hi hj, Matrix.submatrix_apply, wI_midx, wI_midx]
    · rw [emb_out_row _ i j hi, uwb_row hg i j hi]
  · rw [emb_out_col _ i j hj, uwb_col hg j i hj]
end WlocSk.HM
