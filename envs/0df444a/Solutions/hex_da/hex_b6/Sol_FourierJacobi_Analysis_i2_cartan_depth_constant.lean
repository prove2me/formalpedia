-- Prove2me | solution 1 for FourierJacobi.Analysis.i2_cartan_depth_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:36:19.236844+00:00
-- url     : https://prove2.me/submissions/cd204173-a5b2-4cc9-bf63-ba2b934622d5

import Definitions.hex_f8.hex_01.Def_FourierJacobi_Analysis_I2Complete
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_bf.hex_4d.Def_FourierJacobi_Analysis_I2Assembly
import Theorems.hex_0f.hex_3b.Thm_FourierJacobi_Analysis_i0NegativeRowEquiv_val
import Theorems.hex_68.hex_56.Thm_FourierJacobi_Analysis_i2Case10Equiv_val
import Theorems.hex_ba.hex_35.Thm_FourierJacobi_Analysis_i2Case10_cartan
import Theorems.hex_70.hex_f0.Thm_FourierJacobi_Analysis_i2Case1a_cartan
import Theorems.hex_9c.hex_27.Thm_FourierJacobi_Analysis_i2Case1b_cartan
import Theorems.hex_81.hex_37.Thm_FourierJacobi_Analysis_i2Case2_cartan
import Theorems.hex_7c.hex_2e.Thm_FourierJacobi_Analysis_i2Case3a_cartan
import Theorems.hex_a5.hex_5d.Thm_FourierJacobi_Analysis_i2Case3b_cartan
import Theorems.hex_77.hex_6c.Thm_FourierJacobi_Analysis_i2Case3c_cartan
import Theorems.hex_09.hex_a3.Thm_FourierJacobi_Analysis_i2Case3d_cartan
import Theorems.hex_6e.hex_06.Thm_FourierJacobi_Analysis_i2Case4_cartan
import Theorems.hex_bd.hex_76.Thm_FourierJacobi_Analysis_i2Case5_cartan
import Theorems.hex_82.hex_90.Thm_FourierJacobi_Analysis_i2Case6a_cartan
import Theorems.hex_87.hex_f3.Thm_FourierJacobi_Analysis_i2Case6aa_cartan
import Theorems.hex_39.hex_bf.Thm_FourierJacobi_Analysis_i2Case6aaa_cartan
import Theorems.hex_eb.hex_1a.Thm_FourierJacobi_Analysis_i2Case6b_cartan
import Theorems.hex_b5.hex_0b.Thm_FourierJacobi_Analysis_i2Case6bb_cartan
import Theorems.hex_68.hex_fb.Thm_FourierJacobi_Analysis_i2Case6bbb_cartan
import Theorems.hex_2a.hex_a9.Thm_FourierJacobi_Analysis_i2Case6c_cartan
import Theorems.hex_36.hex_8a.Thm_FourierJacobi_Analysis_i2Case6cc_cartan
import Theorems.hex_31.hex_0a.Thm_FourierJacobi_Analysis_i2Case6ccc_cartan
import Theorems.hex_67.hex_15.Thm_FourierJacobi_Analysis_i2Case7_cartan
import Theorems.hex_e2.hex_4e.Thm_FourierJacobi_Analysis_i2Case8a_cartan
import Theorems.hex_8c.hex_07.Thm_FourierJacobi_Analysis_i2Case8b_cartan
import Theorems.hex_3c.hex_e2.Thm_FourierJacobi_Analysis_i2Case8c_cartan
import Theorems.hex_c9.hex_8f.Thm_FourierJacobi_Analysis_i2Case8d_cartan
import Theorems.hex_75.hex_20.Thm_FourierJacobi_Analysis_i2Case9_cartan
import Theorems.hex_e8.hex_eb.Thm_FourierJacobi_Analysis_i2DepthAt_row0
import Theorems.hex_eb.hex_a8.Thm_FourierJacobi_Analysis_i2DepthAt_row1
import Theorems.hex_6b.hex_df.Thm_FourierJacobi_Analysis_i2DepthAt_row10
import Theorems.hex_a2.hex_6a.Thm_FourierJacobi_Analysis_i2DepthAt_row11
import Theorems.hex_f3.hex_06.Thm_FourierJacobi_Analysis_i2DepthAt_row12
import Theorems.hex_7b.hex_e3.Thm_FourierJacobi_Analysis_i2DepthAt_row13
import Theorems.hex_08.hex_8b.Thm_FourierJacobi_Analysis_i2DepthAt_row14
import Theorems.hex_b3.hex_c0.Thm_FourierJacobi_Analysis_i2DepthAt_row15
import Theorems.hex_4e.hex_28.Thm_FourierJacobi_Analysis_i2DepthAt_row16
import Theorems.hex_56.hex_12.Thm_FourierJacobi_Analysis_i2DepthAt_row17
import Theorems.hex_66.hex_22.Thm_FourierJacobi_Analysis_i2DepthAt_row18
import Theorems.hex_2a.hex_d4.Thm_FourierJacobi_Analysis_i2DepthAt_row19
import Theorems.hex_4a.hex_42.Thm_FourierJacobi_Analysis_i2DepthAt_row2
import Theorems.hex_b8.hex_b6.Thm_FourierJacobi_Analysis_i2DepthAt_row20
import Theorems.hex_de.hex_29.Thm_FourierJacobi_Analysis_i2DepthAt_row21
import Theorems.hex_54.hex_f2.Thm_FourierJacobi_Analysis_i2DepthAt_row22
import Theorems.hex_50.hex_ac.Thm_FourierJacobi_Analysis_i2DepthAt_row23
import Theorems.hex_fb.hex_a6.Thm_FourierJacobi_Analysis_i2DepthAt_row24
import Theorems.hex_11.hex_f7.Thm_FourierJacobi_Analysis_i2DepthAt_row3
import Theorems.hex_00.hex_89.Thm_FourierJacobi_Analysis_i2DepthAt_row4
import Theorems.hex_17.hex_0f.Thm_FourierJacobi_Analysis_i2DepthAt_row5
import Theorems.hex_ae.hex_e0.Thm_FourierJacobi_Analysis_i2DepthAt_row6
import Theorems.hex_a8.hex_91.Thm_FourierJacobi_Analysis_i2DepthAt_row7
import Theorems.hex_5a.hex_64.Thm_FourierJacobi_Analysis_i2DepthAt_row8
import Theorems.hex_91.hex_d4.Thm_FourierJacobi_Analysis_i2DepthAt_row9
import Theorems.hex_fa.hex_b9.Thm_FourierJacobi_Analysis_i2DepthMass_row0
import Theorems.hex_db.hex_84.Thm_FourierJacobi_Analysis_i2DepthMass_row1
import Theorems.hex_18.hex_46.Thm_FourierJacobi_Analysis_i2DepthMass_row10
import Theorems.hex_7e.hex_60.Thm_FourierJacobi_Analysis_i2DepthMass_row11
import Theorems.hex_f8.hex_47.Thm_FourierJacobi_Analysis_i2DepthMass_row12
import Theorems.hex_e7.hex_c9.Thm_FourierJacobi_Analysis_i2DepthMass_row13
import Theorems.hex_27.hex_fb.Thm_FourierJacobi_Analysis_i2DepthMass_row14
import Theorems.hex_cf.hex_4c.Thm_FourierJacobi_Analysis_i2DepthMass_row15
import Theorems.hex_02.hex_cc.Thm_FourierJacobi_Analysis_i2DepthMass_row16
import Theorems.hex_4b.hex_ce.Thm_FourierJacobi_Analysis_i2DepthMass_row17
import Theorems.hex_a3.hex_79.Thm_FourierJacobi_Analysis_i2DepthMass_row18
import Theorems.hex_52.hex_eb.Thm_FourierJacobi_Analysis_i2DepthMass_row19
import Theorems.hex_19.hex_87.Thm_FourierJacobi_Analysis_i2DepthMass_row2
import Theorems.hex_3f.hex_bb.Thm_FourierJacobi_Analysis_i2DepthMass_row20
import Theorems.hex_72.hex_f5.Thm_FourierJacobi_Analysis_i2DepthMass_row21
import Theorems.hex_10.hex_78.Thm_FourierJacobi_Analysis_i2DepthMass_row22
import Theorems.hex_d3.hex_d3.Thm_FourierJacobi_Analysis_i2DepthMass_row23
import Theorems.hex_fd.hex_bc.Thm_FourierJacobi_Analysis_i2DepthMass_row24
import Theorems.hex_6f.hex_83.Thm_FourierJacobi_Analysis_i2DepthMass_row3
import Theorems.hex_cd.hex_ca.Thm_FourierJacobi_Analysis_i2DepthMass_row4
import Theorems.hex_9b.hex_07.Thm_FourierJacobi_Analysis_i2DepthMass_row5
import Theorems.hex_8e.hex_82.Thm_FourierJacobi_Analysis_i2DepthMass_row6
import Theorems.hex_ea.hex_30.Thm_FourierJacobi_Analysis_i2DepthMass_row7
import Theorems.hex_1b.hex_25.Thm_FourierJacobi_Analysis_i2DepthMass_row8
import Theorems.hex_93.hex_64.Thm_FourierJacobi_Analysis_i2DepthMass_row9
import Theorems.hex_34.hex_ee.Thm_FourierJacobi_Analysis_i2DepthPredicate_row0
import Theorems.hex_ee.hex_11.Thm_FourierJacobi_Analysis_i2DepthPredicate_row1
import Theorems.hex_f5.hex_89.Thm_FourierJacobi_Analysis_i2DepthPredicate_row10
import Theorems.hex_66.hex_06.Thm_FourierJacobi_Analysis_i2DepthPredicate_row11
import Theorems.hex_1e.hex_b5.Thm_FourierJacobi_Analysis_i2DepthPredicate_row12
import Theorems.hex_06.hex_c3.Thm_FourierJacobi_Analysis_i2DepthPredicate_row13
import Theorems.hex_6f.hex_83.Thm_FourierJacobi_Analysis_i2DepthPredicate_row14
import Theorems.hex_7e.hex_22.Thm_FourierJacobi_Analysis_i2DepthPredicate_row15
import Theorems.hex_76.hex_8a.Thm_FourierJacobi_Analysis_i2DepthPredicate_row16
import Theorems.hex_f8.hex_73.Thm_FourierJacobi_Analysis_i2DepthPredicate_row17
import Theorems.hex_a0.hex_d0.Thm_FourierJacobi_Analysis_i2DepthPredicate_row18
import Theorems.hex_5b.hex_06.Thm_FourierJacobi_Analysis_i2DepthPredicate_row19
import Theorems.hex_69.hex_68.Thm_FourierJacobi_Analysis_i2DepthPredicate_row2
import Theorems.hex_1e.hex_90.Thm_FourierJacobi_Analysis_i2DepthPredicate_row20
import Theorems.hex_ca.hex_1a.Thm_FourierJacobi_Analysis_i2DepthPredicate_row21
import Theorems.hex_43.hex_0a.Thm_FourierJacobi_Analysis_i2DepthPredicate_row22
import Theorems.hex_07.hex_78.Thm_FourierJacobi_Analysis_i2DepthPredicate_row23
import Theorems.hex_48.hex_83.Thm_FourierJacobi_Analysis_i2DepthPredicate_row24
import Theorems.hex_55.hex_da.Thm_FourierJacobi_Analysis_i2DepthPredicate_row3
import Theorems.hex_b0.hex_cc.Thm_FourierJacobi_Analysis_i2DepthPredicate_row4
import Theorems.hex_f9.hex_46.Thm_FourierJacobi_Analysis_i2DepthPredicate_row5
import Theorems.hex_2e.hex_ad.Thm_FourierJacobi_Analysis_i2DepthPredicate_row6
import Theorems.hex_12.hex_bf.Thm_FourierJacobi_Analysis_i2DepthPredicate_row7
import Theorems.hex_78.hex_11.Thm_FourierJacobi_Analysis_i2DepthPredicate_row8
import Theorems.hex_c8.hex_43.Thm_FourierJacobi_Analysis_i2DepthPredicate_row9
import Theorems.hex_81.hex_f5.Thm_FourierJacobi_Analysis_i2RegionTerm_row0
import Theorems.hex_f3.hex_c6.Thm_FourierJacobi_Analysis_i2RegionTerm_row1
import Theorems.hex_29.hex_de.Thm_FourierJacobi_Analysis_i2RegionTerm_row10
import Theorems.hex_7e.hex_7f.Thm_FourierJacobi_Analysis_i2RegionTerm_row11
import Theorems.hex_e4.hex_01.Thm_FourierJacobi_Analysis_i2RegionTerm_row12
import Theorems.hex_8e.hex_c5.Thm_FourierJacobi_Analysis_i2RegionTerm_row13
import Theorems.hex_38.hex_54.Thm_FourierJacobi_Analysis_i2RegionTerm_row14
import Theorems.hex_33.hex_7d.Thm_FourierJacobi_Analysis_i2RegionTerm_row15
import Theorems.hex_9c.hex_4d.Thm_FourierJacobi_Analysis_i2RegionTerm_row16
import Theorems.hex_50.hex_91.Thm_FourierJacobi_Analysis_i2RegionTerm_row17
import Theorems.hex_d0.hex_33.Thm_FourierJacobi_Analysis_i2RegionTerm_row18
import Theorems.hex_fe.hex_1d.Thm_FourierJacobi_Analysis_i2RegionTerm_row19
import Theorems.hex_60.hex_33.Thm_FourierJacobi_Analysis_i2RegionTerm_row2
import Theorems.hex_e7.hex_0f.Thm_FourierJacobi_Analysis_i2RegionTerm_row20
import Theorems.hex_80.hex_0a.Thm_FourierJacobi_Analysis_i2RegionTerm_row21
import Theorems.hex_5c.hex_22.Thm_FourierJacobi_Analysis_i2RegionTerm_row22
import Theorems.hex_38.hex_e9.Thm_FourierJacobi_Analysis_i2RegionTerm_row23
import Theorems.hex_ba.hex_7b.Thm_FourierJacobi_Analysis_i2RegionTerm_row24
import Theorems.hex_06.hex_b5.Thm_FourierJacobi_Analysis_i2RegionTerm_row3
import Theorems.hex_ed.hex_06.Thm_FourierJacobi_Analysis_i2RegionTerm_row4
import Theorems.hex_c3.hex_1e.Thm_FourierJacobi_Analysis_i2RegionTerm_row5
import Theorems.hex_e1.hex_ae.Thm_FourierJacobi_Analysis_i2RegionTerm_row6
import Theorems.hex_80.hex_21.Thm_FourierJacobi_Analysis_i2RegionTerm_row7
import Theorems.hex_b5.hex_63.Thm_FourierJacobi_Analysis_i2RegionTerm_row8
import Theorems.hex_9d.hex_01.Thm_FourierJacobi_Analysis_i2RegionTerm_row9
import Theorems.hex_1f.hex_2c.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row0
import Theorems.hex_f7.hex_76.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row1
import Theorems.hex_55.hex_7b.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row10
import Theorems.hex_a6.hex_fb.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row11
import Theorems.hex_3b.hex_f7.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row12
import Theorems.hex_54.hex_07.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row13
import Theorems.hex_c9.hex_59.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row14
import Theorems.hex_53.hex_09.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row15
import Theorems.hex_49.hex_bb.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row16
import Theorems.hex_08.hex_b6.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row17
import Theorems.hex_94.hex_bd.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row18
import Theorems.hex_5d.hex_4c.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row19
import Theorems.hex_86.hex_88.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row2
import Theorems.hex_42.hex_41.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row20
import Theorems.hex_d6.hex_21.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row21
import Theorems.hex_76.hex_10.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row22
import Theorems.hex_ac.hex_aa.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row23
import Theorems.hex_e4.hex_7a.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row24
import Theorems.hex_45.hex_d0.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row3
import Theorems.hex_5e.hex_93.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row4
import Theorems.hex_ff.hex_ee.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row5
import Theorems.hex_a1.hex_9a.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row6
import Theorems.hex_ab.hex_b4.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row7
import Theorems.hex_30.hex_2d.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row8
import Theorems.hex_c7.hex_2a.Thm_FourierJacobi_Analysis_i2SpatialPredicate_row9
import Theorems.hex_7d.hex_f5.Thm_FourierJacobi_Analysis_masterTerm_zero
import Theorems.hex_0d.hex_00.Thm_FourierJacobi_Analysis_shellMonomial_zero
attribute [local simp] FourierJacobi.Analysis.i0NegativeRowEquiv_val
attribute [local simp] FourierJacobi.Analysis.i2Case10Equiv_val
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row0
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row1
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row10
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row11
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row12
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row13
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row14
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row15
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row16
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row17
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row18
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row19
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row2
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row20
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row21
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row22
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row23
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row24
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row3
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row4
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row5
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row6
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row7
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row8
attribute [local simp] FourierJacobi.Analysis.i2DepthAt_row9
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row0
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row1
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row10
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row11
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row12
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row13
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row14
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row15
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row16
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row17
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row18
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row19
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row2
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row20
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row21
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row22
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row23
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row24
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row3
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row4
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row5
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row6
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row7
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row8
attribute [local simp] FourierJacobi.Analysis.i2DepthMass_row9
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row0
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row1
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row10
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row11
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row12
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row13
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row14
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row15
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row16
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row17
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row18
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row19
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row2
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row20
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row21
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row22
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row23
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row24
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row3
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row4
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row5
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row6
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row7
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row8
attribute [local simp] FourierJacobi.Analysis.i2DepthPredicate_row9
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row0
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row1
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row10
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row11
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row12
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row13
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row14
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row15
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row16
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row17
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row18
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row19
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row2
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row20
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row21
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row22
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row23
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row24
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row3
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row4
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row5
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row6
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row7
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row8
attribute [local simp] FourierJacobi.Analysis.i2RegionTerm_row9
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row0
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row1
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row10
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row11
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row12
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row13
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row14
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row15
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row16
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row17
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row18
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row19
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row2
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row20
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row21
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row22
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row23
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row24
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row3
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row4
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row5
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row6
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row7
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row8
attribute [local simp] FourierJacobi.Analysis.i2SpatialPredicate_row9
attribute [local simp] FourierJacobi.Analysis.masterTerm_zero
attribute [local simp] FourierJacobi.Analysis.shellMonomial_zero



set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace FourierJacobi.Analysis
theorem _root_.solution (ν : Fin 25) (p : I2SpatialRow ν) (c : ℕ)
    (hc : i2DepthPredicate ν c) :
    cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c =
      cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt ν) := by
  fin_cases ν
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 0)
    change i2DepthPredicate 0 c at hc
    rw [i2Case1a_cartan p c, i2Case1a_cartan p (i2DepthAt 0)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 1)
    change i2DepthPredicate 1 c at hc
    rw [i2Case1b_cartan p c, i2Case1b_cartan p (i2DepthAt 1)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 2)
    change i2DepthPredicate 2 c at hc
    rw [i2Case2_cartan p c, i2Case2_cartan p (i2DepthAt 2)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 3)
    change i2DepthPredicate 3 c at hc
    rw [i2Case3a_cartan p c, i2Case3a_cartan p (i2DepthAt 3)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 4)
    change i2DepthPredicate 4 c at hc
    rw [i2Case3b_cartan p c (by simpa using hc), i2Case3b_cartan p (i2DepthAt 4) (by rw [i2DepthAt_row4])]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 5)
    change i2DepthPredicate 5 c at hc
    rw [i2Case3c_cartan p c (by simpa using hc), i2Case3c_cartan p (i2DepthAt 5) (by rw [i2DepthAt_row5])]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 6)
    change i2DepthPredicate 6 c at hc
    rw [i2Case3d_cartan p c (by simpa using hc), i2Case3d_cartan p (i2DepthAt 6) (by rw [i2DepthAt_row6])]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 7)
    change i2DepthPredicate 7 c at hc
    rw [i2Case4_cartan p c, i2Case4_cartan p (i2DepthAt 7)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 8)
    change i2DepthPredicate 8 c at hc
    rw [i2Case5_cartan p c, i2Case5_cartan p (i2DepthAt 8)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 9)
    change i2DepthPredicate 9 c at hc
    rw [i2Case6a_cartan p c, i2Case6a_cartan p (i2DepthAt 9)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 10)
    change i2DepthPredicate 10 c at hc
    rw [i2Case6aa_cartan p c, i2Case6aa_cartan p (i2DepthAt 10)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 11)
    change i2DepthPredicate 11 c at hc
    rw [i2Case6aaa_cartan p c, i2Case6aaa_cartan p (i2DepthAt 11)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 12)
    change i2DepthPredicate 12 c at hc
    rw [i2Case6b_cartan p c, i2Case6b_cartan p (i2DepthAt 12)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 13)
    change i2DepthPredicate 13 c at hc
    rw [i2Case6bb_cartan p c, i2Case6bb_cartan p (i2DepthAt 13)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 14)
    change i2DepthPredicate 14 c at hc
    rw [i2Case6bbb_cartan p c, i2Case6bbb_cartan p (i2DepthAt 14)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 15)
    change i2DepthPredicate 15 c at hc
    rw [i2Case6c_cartan p c, i2Case6c_cartan p (i2DepthAt 15)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 16)
    change i2DepthPredicate 16 c at hc
    rw [i2Case6cc_cartan p c, i2Case6cc_cartan p (i2DepthAt 16)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 17)
    change i2DepthPredicate 17 c at hc
    rw [i2Case6ccc_cartan p c, i2Case6ccc_cartan p (i2DepthAt 17)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 18)
    change i2DepthPredicate 18 c at hc
    rw [i2Case7_cartan p c, i2Case7_cartan p (i2DepthAt 18)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 19)
    change i2DepthPredicate 19 c at hc
    rw [i2Case8a_cartan p c, i2Case8a_cartan p (i2DepthAt 19)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 20)
    change i2DepthPredicate 20 c at hc
    rw [i2Case8b_cartan p c (by simpa using hc), i2Case8b_cartan p (i2DepthAt 20) (by rw [i2DepthAt_row20])]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 21)
    change i2DepthPredicate 21 c at hc
    rw [i2Case8c_cartan p c (by simpa using hc), i2Case8c_cartan p (i2DepthAt 21) (by rw [i2DepthAt_row21])]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 22)
    change i2DepthPredicate 22 c at hc
    rw [i2Case8d_cartan p c (by simpa using hc), i2Case8d_cartan p (i2DepthAt 22) (by rw [i2DepthAt_row22])]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 23)
    change i2DepthPredicate 23 c at hc
    rw [i2Case9_cartan p c, i2Case9_cartan p (i2DepthAt 23)]
  · change cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt 24)
    change i2DepthPredicate 24 c at hc
    rw [i2Case10_cartan p c, i2Case10_cartan p (i2DepthAt 24)]
end FourierJacobi.Analysis
