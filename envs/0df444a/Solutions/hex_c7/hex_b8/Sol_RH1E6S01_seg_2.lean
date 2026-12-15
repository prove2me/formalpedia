-- Prove2me | solution 2 for RH1E6S01.seg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:24.312339+00:00
-- url     : https://prove2.me/submissions/ff122535-92e0-44d0-b396-d11b676462b3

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
import Theorems.hex_f5.hex_e2.Thm_RH1E6S01_group_000
import Theorems.hex_7c.hex_f4.Thm_RH1E6S01_group_001
import Theorems.hex_5f.hex_f6.Thm_RH1E6S01_group_002
import Theorems.hex_9a.hex_96.Thm_RH1E6S01_group_003
import Theorems.hex_cd.hex_03.Thm_RH1E6S01_group_004
import Theorems.hex_73.hex_6b.Thm_RH1E6S01_group_005
import Theorems.hex_37.hex_df.Thm_RH1E6S01_group_006
import Theorems.hex_26.hex_8a.Thm_RH1E6S01_group_007
import Theorems.hex_66.hex_16.Thm_RH1E6S01_group_008
import Theorems.hex_5e.hex_ce.Thm_RH1E6S01_group_009
import Theorems.hex_25.hex_be.Thm_RH1E6S01_group_010
import Theorems.hex_a4.hex_60.Thm_RH1E6S01_group_011
import Theorems.hex_37.hex_a3.Thm_RH1E6S01_group_012
import Theorems.hex_34.hex_a2.Thm_RH1E6S01_group_013
import Theorems.hex_77.hex_ae.Thm_RH1E6S01_group_014
import Theorems.hex_9e.hex_80.Thm_RH1E6S01_group_015
import Theorems.hex_e2.hex_5e.Thm_RH1E6S01_group_016
import Theorems.hex_d6.hex_59.Thm_RH1E6S01_group_017
import Theorems.hex_59.hex_e7.Thm_RH1E6S01_group_018
import Theorems.hex_93.hex_ed.Thm_RH1E6S01_group_019
import Theorems.hex_32.hex_53.Thm_RH1E6S01_group_020
import Theorems.hex_2e.hex_8f.Thm_RH1E6S01_group_021
import Theorems.hex_78.hex_07.Thm_RH1E6S01_group_022
import Theorems.hex_d9.hex_1e.Thm_RH1E6S01_group_023
import Theorems.hex_a7.hex_a5.Thm_RH1E6S01_group_024
import Theorems.hex_6a.hex_be.Thm_RH1E6S01_group_025
import Theorems.hex_4b.hex_b3.Thm_RH1E6S01_group_026
import Theorems.hex_dc.hex_a9.Thm_RH1E6S01_group_027
import Theorems.hex_7c.hex_1f.Thm_RH1E6S01_group_028
import Theorems.hex_9e.hex_e3.Thm_RH1E6S01_group_029
import Theorems.hex_57.hex_c6.Thm_RH1E6S01_group_030
import Theorems.hex_84.hex_84.Thm_RH1E6S01_group_031
import Theorems.hex_45.hex_c9.Thm_RH1E6S01_group_032
import Theorems.hex_0a.hex_e6.Thm_RH1E6S01_group_033
import Theorems.hex_93.hex_30.Thm_RH1E6S01_group_034
import Theorems.hex_e4.hex_94.Thm_RH1E6S01_group_035
import Theorems.hex_54.hex_28.Thm_RH1E6S01_group_036
import Theorems.hex_c0.hex_16.Thm_RH1E6S01_group_037
import Theorems.hex_ce.hex_9a.Thm_RH1E6S01_group_038
import Theorems.hex_a2.hex_05.Thm_RH1E6S01_group_039
import Theorems.hex_a4.hex_1f.Thm_RH1E6S01_group_040
import Theorems.hex_30.hex_5f.Thm_RH1E6S01_group_041
import Theorems.hex_23.hex_ec.Thm_RH1E6S01_group_042
import Theorems.hex_ff.hex_7b.Thm_RH1E6S01_group_043
import Theorems.hex_97.hex_54.Thm_RH1E6S01_group_044
import Theorems.hex_7a.hex_c7.Thm_RH1E6S01_group_045
import Theorems.hex_78.hex_10.Thm_RH1E6S01_group_046
import Theorems.hex_32.hex_0f.Thm_RH1E6S01_group_047
import Theorems.hex_d1.hex_0e.Thm_RH1E6S01_group_048
import Theorems.hex_38.hex_a7.Thm_RH1E6S01_group_049
import Theorems.hex_28.hex_0b.Thm_RH1E6S01_group_050
import Theorems.hex_3c.hex_9b.Thm_RH1E6S01_group_051
import Theorems.hex_84.hex_f6.Thm_RH1E6S01_group_052
import Theorems.hex_5c.hex_1c.Thm_RH1E6S01_group_053
import Theorems.hex_40.hex_66.Thm_RH1E6S01_group_054
import Theorems.hex_16.hex_a7.Thm_RH1E6S01_group_055
import Theorems.hex_5f.hex_be.Thm_RH1E6S01_group_056
import Theorems.hex_0a.hex_b9.Thm_RH1E6S01_group_057
import Theorems.hex_e8.hex_6e.Thm_RH1E6S01_group_058
import Theorems.hex_8a.hex_d2.Thm_RH1E6S01_group_059
import Theorems.hex_e4.hex_2a.Thm_RH1E6S01_group_060
import Theorems.hex_77.hex_44.Thm_RH1E6S01_group_061
import Theorems.hex_fa.hex_81.Thm_RH1E6S01_group_062
import Theorems.hex_39.hex_79.Thm_RH1E6S01_group_063
import Theorems.hex_f4.hex_a4.Thm_RH1E6S01_group_064
import Theorems.hex_c1.hex_1f.Thm_RH1E6S01_group_065
import Theorems.hex_d4.hex_f7.Thm_RH1E6S01_group_066
import Theorems.hex_b5.hex_f7.Thm_RH1E6S01_group_067
import Theorems.hex_c2.hex_e0.Thm_RH1E6S01_group_068
import Theorems.hex_34.hex_c8.Thm_RH1E6S01_group_069
import Theorems.hex_df.hex_c3.Thm_RH1E6S01_group_070
import Theorems.hex_de.hex_7b.Thm_RH1E6S01_group_071
import Theorems.hex_fe.hex_55.Thm_RH1E6S01_group_072
import Theorems.hex_04.hex_09.Thm_RH1E6S01_group_073
import Theorems.hex_59.hex_6e.Thm_RH1E6S01_group_074
import Theorems.hex_ff.hex_fa.Thm_RH1E6S01_group_075
import Theorems.hex_cd.hex_dc.Thm_RH1E6S01_group_076
import Theorems.hex_18.hex_e9.Thm_RH1E6S01_group_077
import Theorems.hex_85.hex_91.Thm_RH1E6S01_group_078
import Theorems.hex_b9.hex_3d.Thm_RH1E6S01_group_079
import Theorems.hex_00.hex_a2.Thm_RH1E6S01_group_080

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem solution : RS5.BandZeros ((9830400000 : ℝ) / 65536) ((13107200000 : ℝ) / 65536) 81418 := by
  simpa using (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_000 RH1E6S01.group_001) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_002 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_003 RH1E6S01.group_004))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_005 RH1E6S01.group_006) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_007 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_008 RH1E6S01.group_009)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_010 RH1E6S01.group_011) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_012 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_013 RH1E6S01.group_014))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_015 RH1E6S01.group_016) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_017 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_018 RH1E6S01.group_019))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_020 RH1E6S01.group_021) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_022 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_023 RH1E6S01.group_024))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_025 RH1E6S01.group_026) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_027 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_028 RH1E6S01.group_029)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_030 RH1E6S01.group_031) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_032 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_033 RH1E6S01.group_034))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_035 RH1E6S01.group_036) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_037 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_038 RH1E6S01.group_039)))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_040 RH1E6S01.group_041) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_042 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_043 RH1E6S01.group_044))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_045 RH1E6S01.group_046) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_047 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_048 RH1E6S01.group_049)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_050 RH1E6S01.group_051) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_052 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_053 RH1E6S01.group_054))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_055 RH1E6S01.group_056) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_057 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_058 RH1E6S01.group_059))))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_060 RH1E6S01.group_061) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_062 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_063 RH1E6S01.group_064))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_065 RH1E6S01.group_066) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_067 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_068 RH1E6S01.group_069)))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_070 RH1E6S01.group_071) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_072 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_073 RH1E6S01.group_074))) (RS5.BandZeros.glue (by norm_num) (by norm_num) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_075 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_076 RH1E6S01.group_077)) (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_078 (RS5.BandZeros.glue (by norm_num) (by norm_num) RH1E6S01.group_079 RH1E6S01.group_080)))))))
