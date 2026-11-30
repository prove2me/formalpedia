-- Prove2me | solution 1 for FourierJacobi.Analysis.hasSum_i2_case9_regionTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:35:47.20387+00:00
-- url     : https://prove2.me/submissions/3c070609-50ba-4ce4-9570-53551463a5c2

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_fe.hex_90.Def_FourierJacobi_Analysis_I2Convergence
import Definitions.hex_f8.hex_01.Def_FourierJacobi_Analysis_I2Complete
import Theorems.hex_e8.hex_eb.Thm_FourierJacobi_Analysis_i2DepthAt_row0
import Theorems.hex_fa.hex_b9.Thm_FourierJacobi_Analysis_i2DepthMass_row0
import Theorems.hex_81.hex_f5.Thm_FourierJacobi_Analysis_i2RegionTerm_row0
import Theorems.hex_eb.hex_a8.Thm_FourierJacobi_Analysis_i2DepthAt_row1
import Theorems.hex_db.hex_84.Thm_FourierJacobi_Analysis_i2DepthMass_row1
import Theorems.hex_f3.hex_c6.Thm_FourierJacobi_Analysis_i2RegionTerm_row1
import Theorems.hex_4a.hex_42.Thm_FourierJacobi_Analysis_i2DepthAt_row2
import Theorems.hex_19.hex_87.Thm_FourierJacobi_Analysis_i2DepthMass_row2
import Theorems.hex_60.hex_33.Thm_FourierJacobi_Analysis_i2RegionTerm_row2
import Theorems.hex_11.hex_f7.Thm_FourierJacobi_Analysis_i2DepthAt_row3
import Theorems.hex_6f.hex_83.Thm_FourierJacobi_Analysis_i2DepthMass_row3
import Theorems.hex_06.hex_b5.Thm_FourierJacobi_Analysis_i2RegionTerm_row3
import Theorems.hex_00.hex_89.Thm_FourierJacobi_Analysis_i2DepthAt_row4
import Theorems.hex_cd.hex_ca.Thm_FourierJacobi_Analysis_i2DepthMass_row4
import Theorems.hex_ed.hex_06.Thm_FourierJacobi_Analysis_i2RegionTerm_row4
import Theorems.hex_17.hex_0f.Thm_FourierJacobi_Analysis_i2DepthAt_row5
import Theorems.hex_9b.hex_07.Thm_FourierJacobi_Analysis_i2DepthMass_row5
import Theorems.hex_c3.hex_1e.Thm_FourierJacobi_Analysis_i2RegionTerm_row5
import Theorems.hex_ae.hex_e0.Thm_FourierJacobi_Analysis_i2DepthAt_row6
import Theorems.hex_8e.hex_82.Thm_FourierJacobi_Analysis_i2DepthMass_row6
import Theorems.hex_e1.hex_ae.Thm_FourierJacobi_Analysis_i2RegionTerm_row6
import Theorems.hex_a8.hex_91.Thm_FourierJacobi_Analysis_i2DepthAt_row7
import Theorems.hex_ea.hex_30.Thm_FourierJacobi_Analysis_i2DepthMass_row7
import Theorems.hex_80.hex_21.Thm_FourierJacobi_Analysis_i2RegionTerm_row7
import Theorems.hex_5a.hex_64.Thm_FourierJacobi_Analysis_i2DepthAt_row8
import Theorems.hex_1b.hex_25.Thm_FourierJacobi_Analysis_i2DepthMass_row8
import Theorems.hex_b5.hex_63.Thm_FourierJacobi_Analysis_i2RegionTerm_row8
import Theorems.hex_91.hex_d4.Thm_FourierJacobi_Analysis_i2DepthAt_row9
import Theorems.hex_93.hex_64.Thm_FourierJacobi_Analysis_i2DepthMass_row9
import Theorems.hex_9d.hex_01.Thm_FourierJacobi_Analysis_i2RegionTerm_row9
import Theorems.hex_6b.hex_df.Thm_FourierJacobi_Analysis_i2DepthAt_row10
import Theorems.hex_18.hex_46.Thm_FourierJacobi_Analysis_i2DepthMass_row10
import Theorems.hex_29.hex_de.Thm_FourierJacobi_Analysis_i2RegionTerm_row10
import Theorems.hex_a2.hex_6a.Thm_FourierJacobi_Analysis_i2DepthAt_row11
import Theorems.hex_7e.hex_60.Thm_FourierJacobi_Analysis_i2DepthMass_row11
import Theorems.hex_7e.hex_7f.Thm_FourierJacobi_Analysis_i2RegionTerm_row11
import Theorems.hex_f3.hex_06.Thm_FourierJacobi_Analysis_i2DepthAt_row12
import Theorems.hex_f8.hex_47.Thm_FourierJacobi_Analysis_i2DepthMass_row12
import Theorems.hex_e4.hex_01.Thm_FourierJacobi_Analysis_i2RegionTerm_row12
import Theorems.hex_7b.hex_e3.Thm_FourierJacobi_Analysis_i2DepthAt_row13
import Theorems.hex_e7.hex_c9.Thm_FourierJacobi_Analysis_i2DepthMass_row13
import Theorems.hex_8e.hex_c5.Thm_FourierJacobi_Analysis_i2RegionTerm_row13
import Theorems.hex_08.hex_8b.Thm_FourierJacobi_Analysis_i2DepthAt_row14
import Theorems.hex_27.hex_fb.Thm_FourierJacobi_Analysis_i2DepthMass_row14
import Theorems.hex_38.hex_54.Thm_FourierJacobi_Analysis_i2RegionTerm_row14
import Theorems.hex_b3.hex_c0.Thm_FourierJacobi_Analysis_i2DepthAt_row15
import Theorems.hex_cf.hex_4c.Thm_FourierJacobi_Analysis_i2DepthMass_row15
import Theorems.hex_33.hex_7d.Thm_FourierJacobi_Analysis_i2RegionTerm_row15
import Theorems.hex_4e.hex_28.Thm_FourierJacobi_Analysis_i2DepthAt_row16
import Theorems.hex_02.hex_cc.Thm_FourierJacobi_Analysis_i2DepthMass_row16
import Theorems.hex_9c.hex_4d.Thm_FourierJacobi_Analysis_i2RegionTerm_row16
import Theorems.hex_56.hex_12.Thm_FourierJacobi_Analysis_i2DepthAt_row17
import Theorems.hex_4b.hex_ce.Thm_FourierJacobi_Analysis_i2DepthMass_row17
import Theorems.hex_50.hex_91.Thm_FourierJacobi_Analysis_i2RegionTerm_row17
import Theorems.hex_66.hex_22.Thm_FourierJacobi_Analysis_i2DepthAt_row18
import Theorems.hex_a3.hex_79.Thm_FourierJacobi_Analysis_i2DepthMass_row18
import Theorems.hex_d0.hex_33.Thm_FourierJacobi_Analysis_i2RegionTerm_row18
import Theorems.hex_2a.hex_d4.Thm_FourierJacobi_Analysis_i2DepthAt_row19
import Theorems.hex_52.hex_eb.Thm_FourierJacobi_Analysis_i2DepthMass_row19
import Theorems.hex_fe.hex_1d.Thm_FourierJacobi_Analysis_i2RegionTerm_row19
import Theorems.hex_b8.hex_b6.Thm_FourierJacobi_Analysis_i2DepthAt_row20
import Theorems.hex_3f.hex_bb.Thm_FourierJacobi_Analysis_i2DepthMass_row20
import Theorems.hex_e7.hex_0f.Thm_FourierJacobi_Analysis_i2RegionTerm_row20
import Theorems.hex_de.hex_29.Thm_FourierJacobi_Analysis_i2DepthAt_row21
import Theorems.hex_72.hex_f5.Thm_FourierJacobi_Analysis_i2DepthMass_row21
import Theorems.hex_80.hex_0a.Thm_FourierJacobi_Analysis_i2RegionTerm_row21
import Theorems.hex_54.hex_f2.Thm_FourierJacobi_Analysis_i2DepthAt_row22
import Theorems.hex_10.hex_78.Thm_FourierJacobi_Analysis_i2DepthMass_row22
import Theorems.hex_5c.hex_22.Thm_FourierJacobi_Analysis_i2RegionTerm_row22
import Theorems.hex_50.hex_ac.Thm_FourierJacobi_Analysis_i2DepthAt_row23
import Theorems.hex_d3.hex_d3.Thm_FourierJacobi_Analysis_i2DepthMass_row23
import Theorems.hex_38.hex_e9.Thm_FourierJacobi_Analysis_i2RegionTerm_row23
import Theorems.hex_fb.hex_a6.Thm_FourierJacobi_Analysis_i2DepthAt_row24
import Theorems.hex_fd.hex_bc.Thm_FourierJacobi_Analysis_i2DepthMass_row24
import Theorems.hex_ba.hex_7b.Thm_FourierJacobi_Analysis_i2RegionTerm_row24
import Theorems.hex_58.hex_68.Thm_FourierJacobi_Analysis_i2_case9_reindexed
import Theorems.hex_a7.hex_2a.Thm_FourierJacobi_Analysis_hasSum_three_geometric
import Theorems.hex_0f.hex_3b.Thm_FourierJacobi_Analysis_i0NegativeRowEquiv_val
import Theorems.hex_68.hex_56.Thm_FourierJacobi_Analysis_i2Case10Equiv_val
import Theorems.hex_5c.hex_47.Thm_FourierJacobi_Analysis_i2_geometric_denominator_ne
import Theorems.hex_7d.hex_f5.Thm_FourierJacobi_Analysis_masterTerm_zero
import Theorems.hex_0d.hex_00.Thm_FourierJacobi_Analysis_shellMonomial_zero
attribute [local simp] FourierJacobi.Analysis.i0NegativeRowEquiv_val
attribute [local simp] FourierJacobi.Analysis.i2Case10Equiv_val
attribute [local simp] FourierJacobi.Analysis.masterTerm_zero
attribute [local simp] FourierJacobi.Analysis.shellMonomial_zero


attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row0
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row0
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row0
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row1
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row1
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row1
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row2
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row2
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row2
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row3
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row3
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row3
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row4
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row4
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row4
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row5
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row5
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row5
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row6
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row6
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row6
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row7
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row7
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row7
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row8
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row8
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row8
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row9
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row9
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row9
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row10
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row10
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row10
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row11
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row11
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row11
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row12
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row12
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row12
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row13
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row13
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row13
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row14
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row14
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row14
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row15
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row15
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row15
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row16
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row16
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row16
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row17
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row17
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row17
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row18
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row18
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row18
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row19
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row19
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row19
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row20
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row20
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row20
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row21
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row21
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row21
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row22
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row22
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row22
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row23
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row23
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row23
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row24
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row24
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row24

set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace FourierJacobi.Analysis
theorem _root_.solution (q t d U V T : ℂ)
    (hq : q * t ^ 2 = 1) (hd : d ≠ 0)
    (hQ : ‖t ^ 2‖ < 1)
    (hN : ‖T * V * t / d‖ < 1)
    (hE : ‖(T * V) ^ 2 * t ^ 2‖ < 1)
    (hF : ‖T * U * t ^ 2‖ < 1)
    : HasSum (fun p : I2SpatialRow 23 => i2SpatialTerm q t d U V T 23 p.val)
      (i2RegionTerm 23 t d (T * U) (T * V)) := by
  have h := hasSum_three_geometric (-q * (1 - t ^ 2) ^ 2 * (d ^ 0) * t ^ 6 * (T * U) ^ 3 * (T * V) ^ 0 * i2DepthMass q 23) (T * V * t / d) ((T * V) ^ 2 * t ^ 2) (T * U * t ^ 2) hN hE hF
  apply i2Case9Equiv.hasSum_iff.mp
  convert h using 1
  · exact funext fun n => i2_case9_reindexed q t d U V T n
  · have ht : t ≠ 0 := by
      intro ht
      simp [ht] at hq
    have hqeq : q = (t ^ 2)⁻¹ := by
      calc
        q = q * (t ^ 2 * (t ^ 2)⁻¹) := by rw [mul_inv_cancel₀ (pow_ne_zero 2 ht), mul_one]
        _ = (t ^ 2)⁻¹ := by rw [← mul_assoc, hq, one_mul]
    have hnQ := i2_geometric_denominator_ne (t ^ 2) hQ
    have hnN := i2_geometric_denominator_ne (T * V * t / d) hN
    have hnE := i2_geometric_denominator_ne ((T * V) ^ 2 * t ^ 2) hE
    have hnF := i2_geometric_denominator_ne (T * U * t ^ 2) hF
    rw [i2RegionTerm_row23, i2DepthMass_row23, hqeq]
    unfold Algebra.regionTerm48
    try simp only [inv_inv, pow_one]
    field_simp
    <;> ring
end FourierJacobi.Analysis
