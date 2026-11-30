-- Prove2me | solution 1 for FourierJacobi.Analysis.explicit_haar_special_abel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:07:57.920577+00:00
-- url     : https://prove2.me/submissions/0d7ba44c-b062-4e5a-962a-272b6150b5a3

import Definitions.hex_a4.hex_e3.Def_FourierJacobi_Analysis_HaarCoreAssembly
import Definitions.hex_ed.hex_5e.Def_FourierJacobi_Analysis_HaarLimits
import Theorems.hex_db.hex_59.Thm_FourierJacobi_Analysis_explicitCoreIntegrand_integrable_damped
import Theorems.hex_88.hex_69.Thm_FourierJacobi_Analysis_corrected_special_haar_comparison
import Theorems.hex_78.hex_25.Thm_FourierJacobi_Algebra_inverseSqrt_lt_one
import Theorems.hex_b2.hex_c8.Thm_FourierJacobi_Algebra_inverseSqrt_pos
import Theorems.hex_f4.hex_90.Thm_FourierJacobi_Analysis_coreCentral_one
import Theorems.hex_23.hex_02.Thm_FourierJacobi_Analysis_coreCentral_two
import Theorems.hex_b7.hex_a2.Thm_FourierJacobi_Analysis_coreCentral_zero
import Theorems.hex_92.hex_4d.Thm_FourierJacobi_Analysis_coreScaleExponent_coe
import Theorems.hex_1b.hex_62.Thm_FourierJacobi_Analysis_dampedRational_one
import Theorems.hex_0f.hex_3b.Thm_FourierJacobi_Analysis_i0NegativeRowEquiv_val
import Theorems.hex_45.hex_61.Thm_FourierJacobi_Analysis_i1r10DepthEquiv_val
import Theorems.hex_90.hex_87.Thm_FourierJacobi_Analysis_i1r10Equiv_val
import Theorems.hex_68.hex_56.Thm_FourierJacobi_Analysis_i2Case10Equiv_val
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
import Theorems.hex_e0.hex_21.Thm_FourierJacobi_Analysis_paper_denominator_special_ne_zero
import Theorems.hex_0d.hex_00.Thm_FourierJacobi_Analysis_shellMonomial_zero
import Theorems.hex_71.hex_f0.Thm_FourierJacobi_Valuations_actualEntryInteger_coe
import Theorems.hex_d8.hex_52.Thm_FourierJacobi_Valuations_actualMinorInteger_coe
import Theorems.hex_6f.hex_25.Thm_FourierJacobi_Valuations_localFieldValuation_zero
attribute [local simp] FourierJacobi.Analysis.coreCentral_one
attribute [local simp] FourierJacobi.Analysis.coreCentral_two
attribute [local simp] FourierJacobi.Analysis.coreCentral_zero
attribute [local simp] FourierJacobi.Analysis.coreScaleExponent_coe
attribute [local simp] FourierJacobi.Analysis.dampedRational_one
attribute [local simp] FourierJacobi.Analysis.i0NegativeRowEquiv_val
attribute [local simp] FourierJacobi.Analysis.i1r10DepthEquiv_val
attribute [local simp] FourierJacobi.Analysis.i1r10Equiv_val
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
attribute [local simp] FourierJacobi.Valuations.actualEntryInteger_coe
attribute [local simp] FourierJacobi.Valuations.actualMinorInteger_coe
attribute [local simp] FourierJacobi.Valuations.localFieldValuation_zero



set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Algebra FourierJacobi.Valuations FourierJacobi.Measure
open MeasureTheory Filter
open scoped Topology
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
local notation "qK" => (residueCardinality K : ℝ)
namespace FourierJacobi.Analysis
theorem _root_.solution
    (a b ε : ℂ) (hq : 2 < qK) (hε : ε = 1 ∨ ε = -1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ha₁ : a ≠ 1) (hb₁ : b ≠ 1) (hab : a ≠ b) (hab₁ : a * b ≠ 1)
    (haε : a ≠ ε) (hbε : b ≠ ε)
    (π : Kˣ) (hπ : localFieldValuation K (π : K) = (1 : WithTop ℤ)) :
    (∀ T ∈ Set.Ioo (0 : ℝ) 1, ∀ r : Fin 3,
      Integrable (explicitCoreIntegrand K qK a b (ε * (inverseSqrt qK : ℂ)) T
        (coreCentral K π r)) (paperCoreMeasure K)) ∧
    paperC qK * paperD1 qK a b (ε * (inverseSqrt qK : ℂ)) *
      paperD2 qK a b (ε * (inverseSqrt qK : ℂ)) ≠ 0 ∧
    Tendsto (fun T => ((1 - ε) / ((qK : ℂ) + 1)) *
      paperExplicitHaarCore K a b (ε * (inverseSqrt qK : ℂ)) T π)
      (𝓝[Set.Ioo 0 1] 1)
      (𝓝 (((1 - ε) / ((qK : ℂ) + 1)) *
        paperE qK a b (ε * (inverseSqrt qK : ℂ)))) := by
  have hq' : 1 < qK := by linarith
  refine ⟨?_, paper_denominator_special_ne_zero qK hq' a b ε ha hb hε haε hbε,
    corrected_special_haar_comparison K a b ε hq hε ha hb ha₁ hb₁ hab hab₁ haε hbε π hπ⟩
  intro T hT r
  have hnε : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hn : ‖ε * (inverseSqrt qK : ℂ)‖ = inverseSqrt qK := by
    simp [hnε, abs_of_pos (inverseSqrt_pos hq')]
  exact explicitCoreIntegrand_integrable_damped K a b (ε * (inverseSqrt qK : ℂ)) T
    hq ha hb hT.1 hT.2 (by rw [hn]) (by rw [hn]; exact (inverseSqrt_lt_one hq').le) π hπ r
end FourierJacobi.Analysis
