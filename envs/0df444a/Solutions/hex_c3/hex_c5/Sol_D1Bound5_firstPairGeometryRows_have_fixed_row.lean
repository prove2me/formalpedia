-- Prove2me | solution 1 for D1Bound5.firstPairGeometryRows_have_fixed_row
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-23T23:52:05.041573+00:00
-- url     : https://prove2.me/submissions/af71a273-e9a8-4ce5-bd53-086c4b6fe05c

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_d6.hex_92.Def_D1Bound5_FirstPairGeometryData_Definitions_001
import Definitions.hex_c1.hex_8f.Def_D1Bound5_FirstPairGeometryData_Definitions_002
import Definitions.hex_65.hex_73.Def_D1Bound5_FirstPairGeometryFixedRows_Definitions
import Definitions.hex_89.hex_00.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_001
import Definitions.hex_2b.hex_58.Def_D1Bound5_OneSmallCutoffArithmetic_Definitions_002
import Theorems.hex_e6.hex_bd.Thm_D1Bound5_firstPairGeometryRow_0_has_fixed_row
import Theorems.hex_d1.hex_19.Thm_D1Bound5_firstPairGeometryRow_10_has_fixed_row
import Theorems.hex_fc.hex_3a.Thm_D1Bound5_firstPairGeometryRow_11_has_fixed_row
import Theorems.hex_4b.hex_5c.Thm_D1Bound5_firstPairGeometryRow_12_has_fixed_row
import Theorems.hex_df.hex_e0.Thm_D1Bound5_firstPairGeometryRow_13_has_fixed_row
import Theorems.hex_92.hex_ae.Thm_D1Bound5_firstPairGeometryRow_14_has_fixed_row
import Theorems.hex_89.hex_34.Thm_D1Bound5_firstPairGeometryRow_15_has_fixed_row
import Theorems.hex_39.hex_c2.Thm_D1Bound5_firstPairGeometryRow_16_has_fixed_row
import Theorems.hex_2e.hex_f2.Thm_D1Bound5_firstPairGeometryRow_17_has_fixed_row
import Theorems.hex_95.hex_bb.Thm_D1Bound5_firstPairGeometryRow_18_has_fixed_row
import Theorems.hex_89.hex_79.Thm_D1Bound5_firstPairGeometryRow_19_has_fixed_row
import Theorems.hex_c1.hex_84.Thm_D1Bound5_firstPairGeometryRow_1_has_fixed_row
import Theorems.hex_5a.hex_5f.Thm_D1Bound5_firstPairGeometryRow_20_has_fixed_row
import Theorems.hex_e5.hex_d8.Thm_D1Bound5_firstPairGeometryRow_21_has_fixed_row
import Theorems.hex_44.hex_ed.Thm_D1Bound5_firstPairGeometryRow_22_has_fixed_row
import Theorems.hex_39.hex_fc.Thm_D1Bound5_firstPairGeometryRow_23_has_fixed_row
import Theorems.hex_09.hex_b7.Thm_D1Bound5_firstPairGeometryRow_24_has_fixed_row
import Theorems.hex_e9.hex_25.Thm_D1Bound5_firstPairGeometryRow_25_has_fixed_row
import Theorems.hex_60.hex_e1.Thm_D1Bound5_firstPairGeometryRow_26_has_fixed_row
import Theorems.hex_56.hex_a4.Thm_D1Bound5_firstPairGeometryRow_27_has_fixed_row
import Theorems.hex_c9.hex_94.Thm_D1Bound5_firstPairGeometryRow_28_has_fixed_row
import Theorems.hex_07.hex_94.Thm_D1Bound5_firstPairGeometryRow_29_has_fixed_row
import Theorems.hex_c4.hex_3b.Thm_D1Bound5_firstPairGeometryRow_2_has_fixed_row
import Theorems.hex_89.hex_d9.Thm_D1Bound5_firstPairGeometryRow_30_has_fixed_row
import Theorems.hex_d6.hex_cc.Thm_D1Bound5_firstPairGeometryRow_31_has_fixed_row
import Theorems.hex_a7.hex_ed.Thm_D1Bound5_firstPairGeometryRow_32_has_fixed_row
import Theorems.hex_a4.hex_24.Thm_D1Bound5_firstPairGeometryRow_33_has_fixed_row
import Theorems.hex_a6.hex_af.Thm_D1Bound5_firstPairGeometryRow_34_has_fixed_row
import Theorems.hex_6c.hex_7c.Thm_D1Bound5_firstPairGeometryRow_35_has_fixed_row
import Theorems.hex_b1.hex_0c.Thm_D1Bound5_firstPairGeometryRow_36_has_fixed_row
import Theorems.hex_dc.hex_cd.Thm_D1Bound5_firstPairGeometryRow_37_has_fixed_row
import Theorems.hex_e1.hex_1e.Thm_D1Bound5_firstPairGeometryRow_38_has_fixed_row
import Theorems.hex_6a.hex_3d.Thm_D1Bound5_firstPairGeometryRow_39_has_fixed_row
import Theorems.hex_74.hex_6d.Thm_D1Bound5_firstPairGeometryRow_3_has_fixed_row
import Theorems.hex_9e.hex_83.Thm_D1Bound5_firstPairGeometryRow_40_has_fixed_row
import Theorems.hex_1c.hex_36.Thm_D1Bound5_firstPairGeometryRow_4_has_fixed_row
import Theorems.hex_78.hex_97.Thm_D1Bound5_firstPairGeometryRow_5_has_fixed_row
import Theorems.hex_52.hex_3b.Thm_D1Bound5_firstPairGeometryRow_6_has_fixed_row
import Theorems.hex_f4.hex_cf.Thm_D1Bound5_firstPairGeometryRow_7_has_fixed_row
import Theorems.hex_84.hex_4f.Thm_D1Bound5_firstPairGeometryRow_8_has_fixed_row
import Theorems.hex_1b.hex_7a.Thm_D1Bound5_firstPairGeometryRow_9_has_fixed_row

section
namespace D1Bound5





set_option maxRecDepth 100000
set_option maxHeartbeats 0



















































































theorem _root_.solution (g : FirstPairGeometryRow)
    (hg : g ∈ firstPairGeometryRows) :
    ∃ r ∈ oneSmallCutoffRows, FirstPairGeometryMatches g r := by
  simp only [firstPairGeometryRows,List.mem_cons,List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact firstPairGeometryRow_0_has_fixed_row
  · exact firstPairGeometryRow_1_has_fixed_row
  · exact firstPairGeometryRow_2_has_fixed_row
  · exact firstPairGeometryRow_3_has_fixed_row
  · exact firstPairGeometryRow_4_has_fixed_row
  · exact firstPairGeometryRow_5_has_fixed_row
  · exact firstPairGeometryRow_6_has_fixed_row
  · exact firstPairGeometryRow_7_has_fixed_row
  · exact firstPairGeometryRow_8_has_fixed_row
  · exact firstPairGeometryRow_9_has_fixed_row
  · exact firstPairGeometryRow_10_has_fixed_row
  · exact firstPairGeometryRow_11_has_fixed_row
  · exact firstPairGeometryRow_12_has_fixed_row
  · exact firstPairGeometryRow_13_has_fixed_row
  · exact firstPairGeometryRow_14_has_fixed_row
  · exact firstPairGeometryRow_15_has_fixed_row
  · exact firstPairGeometryRow_16_has_fixed_row
  · exact firstPairGeometryRow_17_has_fixed_row
  · exact firstPairGeometryRow_18_has_fixed_row
  · exact firstPairGeometryRow_19_has_fixed_row
  · exact firstPairGeometryRow_20_has_fixed_row
  · exact firstPairGeometryRow_21_has_fixed_row
  · exact firstPairGeometryRow_22_has_fixed_row
  · exact firstPairGeometryRow_23_has_fixed_row
  · exact firstPairGeometryRow_24_has_fixed_row
  · exact firstPairGeometryRow_25_has_fixed_row
  · exact firstPairGeometryRow_26_has_fixed_row
  · exact firstPairGeometryRow_27_has_fixed_row
  · exact firstPairGeometryRow_28_has_fixed_row
  · exact firstPairGeometryRow_29_has_fixed_row
  · exact firstPairGeometryRow_30_has_fixed_row
  · exact firstPairGeometryRow_31_has_fixed_row
  · exact firstPairGeometryRow_32_has_fixed_row
  · exact firstPairGeometryRow_33_has_fixed_row
  · exact firstPairGeometryRow_34_has_fixed_row
  · exact firstPairGeometryRow_35_has_fixed_row
  · exact firstPairGeometryRow_36_has_fixed_row
  · exact firstPairGeometryRow_37_has_fixed_row
  · exact firstPairGeometryRow_38_has_fixed_row
  · exact firstPairGeometryRow_39_has_fixed_row
  · exact firstPairGeometryRow_40_has_fixed_row

end D1Bound5
end
