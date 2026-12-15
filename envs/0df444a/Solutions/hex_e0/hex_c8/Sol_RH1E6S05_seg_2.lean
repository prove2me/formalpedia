-- Prove2me | solution 2 for RH1E6S05.seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:48.534463+00:00
-- url     : https://prove2.me/submissions/1c6ef9b4-ea19-4b5d-9122-14f6948d17cc

import Definitions.hex_3e.hex_79.Def_ArdaRH65K_DlvpTheta
import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_6f.hex_34.Def_ArdaRH65K_RS4_Sound
import Definitions.hex_85.hex_b3.Def_ArdaRH65K_RS5_Band
import Definitions.hex_d6.hex_40.Def_ArdaRH65K_RS5_Sound
import Definitions.hex_84.hex_73.Def_ArdaRH65K_RS5_Z
import Definitions.hex_c4.hex_e4.Def_ArdaRH65K_RSTheta
import Definitions.hex_7b.hex_b2.Def_ArdaRH65K_RS_B2
import Definitions.hex_94.hex_66.Def_ArdaRH65K_RS_B3
import Definitions.hex_36.hex_65.Def_ArdaRH65K_RS_B3Sharp
import Definitions.hex_be.hex_37.Def_ArdaRH65K_RS_C0
import Definitions.hex_6f.hex_a3.Def_ArdaRH65K_RS_Entire
import Definitions.hex_a3.hex_b6.Def_ArdaRH65K_RS_Fold
import Definitions.hex_ef.hex_bd.Def_ArdaRH65K_RS_Kernel
import Definitions.hex_17.hex_42.Def_ArdaRH65K_RS_Mellin
import Definitions.hex_e7.hex_0f.Def_ArdaRH65K_RS_Strip
import Definitions.hex_27.hex_51.Def_ArdaRH65K_ThetaConverge
import Definitions.hex_1e.hex_d9.Def_ArdaRH65K_ThetaValue
import Definitions.hex_1d.hex_6f.Def_ArdaRH65K_XiLineZeros
import Definitions.hex_fc.hex_6c.Def_ArdaRS_Arithmetic
import Definitions.hex_f3.hex_3d.Def_ArdaRS_Band
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_a0.hex_9c.Def_ArdaRS_Dyadic
import Definitions.hex_f5.hex_55.Def_ArdaRS_DyadicOps
import Definitions.hex_de.hex_af.Def_ArdaRS_Evaluator
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_fa.hex_e8.Thm_RH1E6S05_group_000
import Theorems.hex_3f.hex_41.Thm_RH1E6S05_group_001
import Theorems.hex_72.hex_f1.Thm_RH1E6S05_group_002
import Theorems.hex_8a.hex_dd.Thm_RH1E6S05_group_003
import Theorems.hex_d6.hex_9a.Thm_RH1E6S05_group_004
import Theorems.hex_6d.hex_8c.Thm_RH1E6S05_group_005
import Theorems.hex_e6.hex_e4.Thm_RH1E6S05_group_006
import Theorems.hex_d5.hex_92.Thm_RH1E6S05_group_007
import Theorems.hex_36.hex_bc.Thm_RH1E6S05_group_008
import Theorems.hex_4e.hex_14.Thm_RH1E6S05_group_009
import Theorems.hex_81.hex_c8.Thm_RH1E6S05_group_010
import Theorems.hex_0d.hex_77.Thm_RH1E6S05_group_011
import Theorems.hex_4b.hex_46.Thm_RH1E6S05_group_012
import Theorems.hex_7e.hex_6d.Thm_RH1E6S05_group_013
import Theorems.hex_46.hex_7a.Thm_RH1E6S05_group_014
import Theorems.hex_70.hex_3d.Thm_RH1E6S05_group_015
import Theorems.hex_15.hex_b5.Thm_RH1E6S05_group_016
import Theorems.hex_ce.hex_73.Thm_RH1E6S05_group_017
import Theorems.hex_e8.hex_f5.Thm_RH1E6S05_group_018
import Theorems.hex_55.hex_bf.Thm_RH1E6S05_group_019
import Theorems.hex_d2.hex_65.Thm_RH1E6S05_group_020
import Theorems.hex_0a.hex_04.Thm_RH1E6S05_group_021
import Theorems.hex_05.hex_e0.Thm_RH1E6S05_group_022
import Theorems.hex_55.hex_e9.Thm_RH1E6S05_group_023
import Theorems.hex_dc.hex_96.Thm_RH1E6S05_group_024
import Theorems.hex_29.hex_39.Thm_RH1E6S05_group_025
import Theorems.hex_e1.hex_4b.Thm_RH1E6S05_group_026
import Theorems.hex_df.hex_8d.Thm_RH1E6S05_group_027
import Theorems.hex_4d.hex_17.Thm_RH1E6S05_group_028
import Theorems.hex_c9.hex_89.Thm_RH1E6S05_group_029
import Theorems.hex_db.hex_3b.Thm_RH1E6S05_group_030
import Theorems.hex_d6.hex_08.Thm_RH1E6S05_group_031
import Theorems.hex_3c.hex_e5.Thm_RH1E6S05_group_032
import Theorems.hex_5f.hex_ca.Thm_RH1E6S05_group_033
import Theorems.hex_2a.hex_0e.Thm_RH1E6S05_group_034
import Theorems.hex_e4.hex_f6.Thm_RH1E6S05_group_035
import Theorems.hex_ab.hex_fb.Thm_RH1E6S05_group_036
import Theorems.hex_3a.hex_2b.Thm_RH1E6S05_group_037
import Theorems.hex_15.hex_f7.Thm_RH1E6S05_group_038
import Theorems.hex_d4.hex_d8.Thm_RH1E6S05_group_039
import Theorems.hex_ba.hex_a4.Thm_RH1E6S05_group_040
import Theorems.hex_e4.hex_2b.Thm_RH1E6S05_group_041
import Theorems.hex_45.hex_96.Thm_RH1E6S05_group_042
import Theorems.hex_bc.hex_41.Thm_RH1E6S05_group_043
import Theorems.hex_62.hex_1a.Thm_RH1E6S05_group_044
import Theorems.hex_fb.hex_55.Thm_RH1E6S05_group_045
import Theorems.hex_4d.hex_1a.Thm_RH1E6S05_group_046
import Theorems.hex_45.hex_9f.Thm_RH1E6S05_group_047
import Theorems.hex_83.hex_25.Thm_RH1E6S05_group_048
import Theorems.hex_ea.hex_eb.Thm_RH1E6S05_group_049
import Theorems.hex_39.hex_31.Thm_RH1E6S05_group_050
import Theorems.hex_6c.hex_7a.Thm_RH1E6S05_group_051
import Theorems.hex_de.hex_cc.Thm_RH1E6S05_group_052
import Theorems.hex_92.hex_ca.Thm_RH1E6S05_group_053
import Theorems.hex_00.hex_93.Thm_RH1E6S05_group_054
import Theorems.hex_66.hex_6d.Thm_RH1E6S05_group_055
import Theorems.hex_90.hex_f5.Thm_RH1E6S05_group_056
import Theorems.hex_c4.hex_7c.Thm_RH1E6S05_group_057
import Theorems.hex_45.hex_82.Thm_RH1E6S05_group_058
import Theorems.hex_64.hex_0f.Thm_RH1E6S05_group_059
import Theorems.hex_43.hex_ea.Thm_RH1E6S05_group_060
import Theorems.hex_eb.hex_39.Thm_RH1E6S05_group_061
import Theorems.hex_55.hex_82.Thm_RH1E6S05_group_062
import Theorems.hex_bf.hex_ef.Thm_RH1E6S05_group_063
import Theorems.hex_b8.hex_f6.Thm_RH1E6S05_group_064
import Theorems.hex_7f.hex_63.Thm_RH1E6S05_group_065
import Theorems.hex_98.hex_8c.Thm_RH1E6S05_group_066
import Theorems.hex_31.hex_69.Thm_RH1E6S05_group_067
import Theorems.hex_8e.hex_eb.Thm_RH1E6S05_group_068
import Theorems.hex_e6.hex_72.Thm_RH1E6S05_group_069
import Theorems.hex_f1.hex_0b.Thm_RH1E6S05_group_070
import Theorems.hex_ba.hex_6d.Thm_RH1E6S05_group_071
import Theorems.hex_cc.hex_f6.Thm_RH1E6S05_group_072
import Theorems.hex_1e.hex_c8.Thm_RH1E6S05_group_073
import Theorems.hex_3f.hex_90.Thm_RH1E6S05_group_074
import Theorems.hex_0a.hex_b2.Thm_RH1E6S05_group_075
import Theorems.hex_f3.hex_b5.Thm_RH1E6S05_group_076
import Theorems.hex_1d.hex_26.Thm_RH1E6S05_group_077
import Theorems.hex_69.hex_aa.Thm_RH1E6S05_group_078
import Theorems.hex_93.hex_1d.Thm_RH1E6S05_group_079
import Theorems.hex_11.hex_19.Thm_RH1E6S05_group_080
import Theorems.hex_11.hex_c0.Thm_RH1E6S05_group_081
import Theorems.hex_67.hex_a0.Thm_RH1E6S05_group_082
import Theorems.hex_65.hex_92.Thm_RH1E6S05_group_083
import Theorems.hex_a1.hex_18.Thm_RH1E6S05_group_084
import Theorems.hex_24.hex_a5.Thm_RH1E6S05_group_085
import Theorems.hex_83.hex_9d.Thm_RH1E6S05_part_086_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem solution : RS5.BandZeros ((22937600000 : ℝ) / 65536) ((26214400000 : ℝ) / 65536) 87504 := by
  simpa using (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_000 RH1E6S05.group_001) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_002 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_003 RH1E6S05.group_004))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_005 RH1E6S05.group_006) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_007 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_008 RH1E6S05.group_009)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_010 RH1E6S05.group_011) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_012 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_013 RH1E6S05.group_014))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_015 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_016 RH1E6S05.group_017)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_018 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_019 RH1E6S05.group_020))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_021 RH1E6S05.group_022) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_023 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_024 RH1E6S05.group_025))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_026 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_027 RH1E6S05.group_028)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_029 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_030 RH1E6S05.group_031)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_032 RH1E6S05.group_033) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_034 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_035 RH1E6S05.group_036))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_037 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_038 RH1E6S05.group_039)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_040 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_041 RH1E6S05.group_042)))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_043 RH1E6S05.group_044) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_045 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_046 RH1E6S05.group_047))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_048 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_049 RH1E6S05.group_050)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_051 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_052 RH1E6S05.group_053)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_054 RH1E6S05.group_055) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_056 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_057 RH1E6S05.group_058))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_059 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_060 RH1E6S05.group_061)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_062 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_063 RH1E6S05.group_064))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_065 RH1E6S05.group_066) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_067 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_068 RH1E6S05.group_069))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_070 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_071 RH1E6S05.group_072)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_073 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_074 RH1E6S05.group_075)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_076 RH1E6S05.group_077) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_078 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_079 RH1E6S05.group_080))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_081 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_082 RH1E6S05.group_083)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_084 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S05.group_085 RH1E6S05.part_086_0)))))))
