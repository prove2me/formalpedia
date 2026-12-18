-- Prove2me | solution 1 for sudoku16_xor_weight55_exterior_cell_exclusions_residual_obligation
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T06:57:20.820352+00:00
-- url     : https://prove2.me/submissions/05d12076-ac4e-4b7d-a9c3-d42e22a0b40e

import Theorems.hex_e2.hex_fb.Thm_ResidualReplay_chunk000
import Theorems.hex_a1.hex_2f.Thm_ResidualReplay_chunk001
import Theorems.hex_1e.hex_18.Thm_ResidualReplay_chunk002
import Theorems.hex_8a.hex_fe.Thm_ResidualReplay_chunk003
import Theorems.hex_4f.hex_bd.Thm_ResidualReplay_chunk004
import Theorems.hex_72.hex_36.Thm_ResidualReplay_chunk005
import Theorems.hex_10.hex_fe.Thm_ResidualReplay_chunk006
import Theorems.hex_5e.hex_ab.Thm_ResidualReplay_chunk007
import Theorems.hex_91.hex_1a.Thm_ResidualReplay_chunk008
import Theorems.hex_86.hex_9c.Thm_ResidualReplay_chunk009
import Theorems.hex_4b.hex_ee.Thm_ResidualReplay_chunk010
import Theorems.hex_97.hex_87.Thm_ResidualReplay_chunk011
import Theorems.hex_03.hex_c9.Thm_ResidualReplay_chunk012
import Theorems.hex_ae.hex_78.Thm_ResidualReplay_chunk013
import Theorems.hex_ba.hex_8a.Thm_ResidualReplay_chunk014
import Theorems.hex_29.hex_ab.Thm_ResidualReplay_chunk015
import Theorems.hex_70.hex_e4.Thm_ResidualReplay_chunk016
import Theorems.hex_6d.hex_13.Thm_ResidualReplay_chunk017
import Theorems.hex_e8.hex_9d.Thm_ResidualReplay_chunk018
import Theorems.hex_4f.hex_40.Thm_ResidualReplay_chunk019
import Theorems.hex_23.hex_88.Thm_ResidualReplay_chunk020
import Theorems.hex_81.hex_e9.Thm_ResidualReplay_chunk021
import Theorems.hex_31.hex_6a.Thm_ResidualReplay_chunk022
import Theorems.hex_e7.hex_e8.Thm_ResidualReplay_chunk023
import Theorems.hex_53.hex_04.Thm_ResidualReplay_chunk024
import Theorems.hex_43.hex_0c.Thm_ResidualReplay_chunk025
import Theorems.hex_88.hex_08.Thm_ResidualReplay_chunk026
import Theorems.hex_00.hex_51.Thm_ResidualReplay_chunk027
import Theorems.hex_d0.hex_93.Thm_ResidualReplay_chunk028
import Theorems.hex_42.hex_4d.Thm_ResidualReplay_chunk029
import Theorems.hex_9c.hex_65.Thm_ResidualReplay_chunk030
import Theorems.hex_fb.hex_e0.Thm_ResidualReplay_chunk031
import Theorems.hex_bb.hex_21.Thm_ResidualReplay_chunk032
import Theorems.hex_cc.hex_b0.Thm_ResidualReplay_chunk033
import Theorems.hex_ad.hex_80.Thm_ResidualReplay_chunk034
import Theorems.hex_72.hex_87.Thm_ResidualReplay_chunk035
import Theorems.hex_2f.hex_05.Thm_ResidualReplay_chunk036
import Theorems.hex_38.hex_52.Thm_ResidualReplay_chunk037
import Theorems.hex_50.hex_e5.Thm_ResidualReplay_chunk038
import Theorems.hex_f4.hex_5d.Thm_ResidualReplay_chunk039
import Theorems.hex_b6.hex_da.Thm_ResidualReplay_chunk040
import Theorems.hex_87.hex_4b.Thm_ResidualReplay_chunk041
import Theorems.hex_f1.hex_3b.Thm_ResidualReplay_chunk042
import Theorems.hex_b8.hex_e9.Thm_ResidualReplay_chunk043
import Theorems.hex_1d.hex_1e.Thm_ResidualReplay_chunk044
import Theorems.hex_77.hex_6f.Thm_ResidualReplay_chunk045
import Theorems.hex_5d.hex_f5.Thm_ResidualReplay_chunk046
import Theorems.hex_d9.hex_e7.Thm_ResidualReplay_chunk047
import Theorems.hex_fd.hex_fe.Thm_ResidualReplay_chunk048
import Theorems.hex_df.hex_4e.Thm_ResidualReplay_chunk049
import Theorems.hex_9b.hex_db.Thm_ResidualReplay_chunk050
import Theorems.hex_5a.hex_5b.Thm_ResidualReplay_chunk051
import Theorems.hex_be.hex_82.Thm_ResidualReplay_chunk052
import Theorems.hex_82.hex_62.Thm_ResidualReplay_chunk053
import Theorems.hex_40.hex_8f.Thm_ResidualReplay_chunk054
import Theorems.hex_10.hex_37.Thm_ResidualReplay_chunk055
import Theorems.hex_9a.hex_d2.Thm_ResidualReplay_chunk056
import Theorems.hex_8e.hex_49.Thm_ResidualReplay_chunk057
import Theorems.hex_ae.hex_0a.Thm_ResidualReplay_chunk058
import Theorems.hex_4a.hex_5f.Thm_ResidualReplay_chunk059
import Theorems.hex_c7.hex_d6.Thm_ResidualReplay_chunk060
import Theorems.hex_e9.hex_e1.Thm_ResidualReplay_chunk061
import Theorems.hex_b4.hex_40.Thm_ResidualReplay_chunk062
import Theorems.hex_98.hex_82.Thm_ResidualReplay_chunk063
import Theorems.hex_00.hex_06.Thm_ResidualReplay_chunk064
import Theorems.hex_f0.hex_76.Thm_ResidualReplay_chunk065
import Theorems.hex_97.hex_e1.Thm_ResidualReplay_chunk066
import Theorems.hex_90.hex_a1.Thm_ResidualReplay_chunk067
import Theorems.hex_81.hex_b5.Thm_ResidualReplay_chunk068
import Theorems.hex_b6.hex_e9.Thm_ResidualReplay_chunk069
import Theorems.hex_5d.hex_d2.Thm_ResidualReplay_chunk070
import Theorems.hex_5b.hex_35.Thm_ResidualReplay_chunk071
import Theorems.hex_12.hex_c3.Thm_ResidualReplay_chunk072
import Theorems.hex_7b.hex_aa.Thm_ResidualReplay_chunk073
import Theorems.hex_3b.hex_e9.Thm_ResidualReplay_chunk074
import Theorems.hex_a3.hex_b3.Thm_ResidualReplay_chunk075
import Theorems.hex_eb.hex_34.Thm_ResidualReplay_chunk076
import Theorems.hex_55.hex_1c.Thm_ResidualReplay_chunk077
import Theorems.hex_83.hex_2d.Thm_ResidualReplay_chunk078
import Theorems.hex_a4.hex_87.Thm_ResidualReplay_chunk079
import Theorems.hex_98.hex_bf.Thm_ResidualReplay_chunk080
import Theorems.hex_61.hex_a4.Thm_ResidualReplay_chunk081
import Theorems.hex_f0.hex_b1.Thm_ResidualReplay_chunk082
import Theorems.hex_9c.hex_af.Thm_ResidualReplay_chunk083
import Theorems.hex_66.hex_3b.Thm_ResidualReplay_chunk084
import Theorems.hex_14.hex_94.Thm_ResidualReplay_chunk085
import Theorems.hex_0e.hex_0c.Thm_ResidualReplay_chunk086
import Theorems.hex_45.hex_c7.Thm_ResidualReplay_chunk087
import Theorems.hex_41.hex_55.Thm_ResidualReplay_chunk088
import Theorems.hex_6d.hex_f0.Thm_ResidualReplay_chunk089
import Theorems.hex_24.hex_56.Thm_ResidualReplay_chunk090
import Theorems.hex_36.hex_bf.Thm_ResidualReplay_chunk091
import Theorems.hex_51.hex_6a.Thm_ResidualReplay_chunk092
import Theorems.hex_63.hex_5f.Thm_ResidualReplay_chunk093
import Theorems.hex_d8.hex_8e.Thm_ResidualReplay_chunk094
import Theorems.hex_66.hex_49.Thm_ResidualReplay_chunk095
import Theorems.hex_58.hex_90.Thm_ResidualReplay_chunk096
import Theorems.hex_07.hex_da.Thm_ResidualReplay_chunk097
import Theorems.hex_2c.hex_0b.Thm_ResidualReplay_chunk098
import Theorems.hex_61.hex_13.Thm_ResidualReplay_chunk099
import Theorems.hex_0a.hex_65.Thm_ResidualReplay_chunk100
import Theorems.hex_16.hex_1b.Thm_ResidualReplay_chunk101
import Theorems.hex_21.hex_72.Thm_ResidualReplay_chunk102
import Theorems.hex_f7.hex_0e.Thm_ResidualReplay_chunk103
import Theorems.hex_f0.hex_e6.Thm_ResidualReplay_chunk104
import Theorems.hex_c4.hex_06.Thm_ResidualReplay_chunk105
import Theorems.hex_10.hex_1f.Thm_ResidualReplay_chunk106
import Theorems.hex_f0.hex_c9.Thm_ResidualReplay_chunk107
import Theorems.hex_13.hex_41.Thm_ResidualReplay_chunk108
import Theorems.hex_62.hex_78.Thm_ResidualReplay_chunk109
import Theorems.hex_fd.hex_b3.Thm_ResidualReplay_chunk110
import Theorems.hex_68.hex_fa.Thm_ResidualReplay_chunk111
import Theorems.hex_d1.hex_c6.Thm_ResidualReplay_chunk112
import Theorems.hex_86.hex_2f.Thm_ResidualReplay_chunk113
import Theorems.hex_d5.hex_f9.Thm_ResidualReplay_chunk114
import Theorems.hex_0a.hex_e0.Thm_ResidualReplay_chunk115
import Theorems.hex_2e.hex_bd.Thm_ResidualReplay_chunk116
import Theorems.hex_65.hex_33.Thm_ResidualReplay_chunk117
import Theorems.hex_74.hex_1e.Thm_ResidualReplay_chunk118
import Theorems.hex_01.hex_c5.Thm_ResidualReplay_chunk119
import Theorems.hex_d7.hex_d7.Thm_ResidualReplay_chunk120
import Theorems.hex_ca.hex_05.Thm_ResidualReplay_chunk121
import Theorems.hex_db.hex_2a.Thm_ResidualReplay_chunk122
import Theorems.hex_67.hex_f4.Thm_ResidualReplay_chunk123
import Theorems.hex_72.hex_31.Thm_ResidualReplay_chunk124
import Theorems.hex_be.hex_0f.Thm_ResidualReplay_chunk125
import Theorems.hex_ba.hex_b5.Thm_ResidualReplay_chunk126
import Theorems.hex_63.hex_44.Thm_ResidualReplay_chunk127
import Theorems.hex_6f.hex_4d.Thm_ResidualReplay_chunk128
import Theorems.hex_6d.hex_44.Thm_ResidualReplay_chunk129
import Theorems.hex_cb.hex_61.Thm_ResidualReplay_chunk130
import Theorems.hex_4c.hex_0a.Thm_ResidualReplay_chunk131
import Theorems.hex_c9.hex_75.Thm_ResidualReplay_chunk132
import Theorems.hex_6d.hex_9d.Thm_ResidualReplay_chunk133
import Theorems.hex_08.hex_f8.Thm_ResidualReplay_chunk134
import Theorems.hex_f7.hex_1b.Thm_ResidualReplay_chunk135
import Theorems.hex_34.hex_70.Thm_ResidualReplay_chunk136
import Theorems.hex_bb.hex_9b.Thm_ResidualReplay_chunk137
import Theorems.hex_ee.hex_83.Thm_ResidualReplay_chunk138
import Theorems.hex_85.hex_8e.Thm_ResidualReplay_chunk139
import Theorems.hex_1f.hex_e6.Thm_ResidualReplay_chunk140
import Theorems.hex_49.hex_30.Thm_ResidualReplay_chunk141
import Theorems.hex_9a.hex_44.Thm_ResidualReplay_chunk142
import Theorems.hex_4b.hex_b4.Thm_ResidualReplay_chunk143
import Theorems.hex_03.hex_96.Thm_ResidualReplay_chunk144
import Theorems.hex_c2.hex_f3.Thm_ResidualReplay_chunk145
import Theorems.hex_67.hex_ba.Thm_ResidualReplay_chunk146
import Theorems.hex_dd.hex_2d.Thm_ResidualReplay_chunk147
import Theorems.hex_33.hex_46.Thm_ResidualReplay_chunk148
import Theorems.hex_c1.hex_c1.Thm_ResidualReplay_chunk149
import Theorems.hex_47.hex_62.Thm_ResidualReplay_chunk150
import Theorems.hex_f4.hex_86.Thm_ResidualReplay_chunk151
import Theorems.hex_17.hex_73.Thm_ResidualReplay_chunk152
import Theorems.hex_ff.hex_93.Thm_ResidualReplay_chunk153
import Theorems.hex_e5.hex_5c.Thm_ResidualReplay_chunk154
import Theorems.hex_88.hex_3a.Thm_ResidualReplay_chunk155
import Theorems.hex_ad.hex_5a.Thm_ResidualReplay_chunk156
import Theorems.hex_bb.hex_25.Thm_ResidualReplay_chunk157
import Theorems.hex_ee.hex_5b.Thm_ResidualReplay_chunk158
import Theorems.hex_e8.hex_fc.Thm_ResidualReplay_chunk159
import Theorems.hex_f0.hex_49.Thm_ResidualReplay_chunk160
import Theorems.hex_9f.hex_12.Thm_ResidualReplay_chunk161
import Theorems.hex_42.hex_2f.Thm_ResidualReplay_chunk162
import Theorems.hex_25.hex_71.Thm_ResidualReplay_chunk163
import Theorems.hex_89.hex_97.Thm_ResidualReplay_chunk164

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048
open ExteriorCellExclusions Weight55Exterior

theorem solution : ∀ a : Nat → Bool, Weight55Exterior.Model a → ¬ Weight55Switch.Anchored a → ExteriorCellExclusions.Remaining a := by
  intro a model _ i pair
  have init : OptReplay.Before certDb a 20877 := certInitialSat model i pair
  have checked000 : OptReplay.Before certDb a 24397 :=
    ResidualReplay.chunk000 a init
  have checked001 : OptReplay.Before certDb a 27597 :=
    ResidualReplay.chunk001 a checked000
  have checked002 : OptReplay.Before certDb a 30477 :=
    ResidualReplay.chunk002 a checked001
  have checked003 : OptReplay.Before certDb a 33677 :=
    ResidualReplay.chunk003 a checked002
  have checked004 : OptReplay.Before certDb a 36877 :=
    ResidualReplay.chunk004 a checked003
  have checked005 : OptReplay.Before certDb a 40077 :=
    ResidualReplay.chunk005 a checked004
  have checked006 : OptReplay.Before certDb a 42957 :=
    ResidualReplay.chunk006 a checked005
  have checked007 : OptReplay.Before certDb a 45837 :=
    ResidualReplay.chunk007 a checked006
  have checked008 : OptReplay.Before certDb a 48717 :=
    ResidualReplay.chunk008 a checked007
  have checked009 : OptReplay.Before certDb a 51597 :=
    ResidualReplay.chunk009 a checked008
  have checked010 : OptReplay.Before certDb a 54477 :=
    ResidualReplay.chunk010 a checked009
  have checked011 : OptReplay.Before certDb a 57997 :=
    ResidualReplay.chunk011 a checked010
  have checked012 : OptReplay.Before certDb a 60557 :=
    ResidualReplay.chunk012 a checked011
  have checked013 : OptReplay.Before certDb a 63117 :=
    ResidualReplay.chunk013 a checked012
  have checked014 : OptReplay.Before certDb a 65357 :=
    ResidualReplay.chunk014 a checked013
  have checked015 : OptReplay.Before certDb a 67277 :=
    ResidualReplay.chunk015 a checked014
  have checked016 : OptReplay.Before certDb a 69197 :=
    ResidualReplay.chunk016 a checked015
  have checked017 : OptReplay.Before certDb a 71117 :=
    ResidualReplay.chunk017 a checked016
  have checked018 : OptReplay.Before certDb a 73037 :=
    ResidualReplay.chunk018 a checked017
  have checked019 : OptReplay.Before certDb a 75277 :=
    ResidualReplay.chunk019 a checked018
  have checked020 : OptReplay.Before certDb a 77197 :=
    ResidualReplay.chunk020 a checked019
  have checked021 : OptReplay.Before certDb a 79117 :=
    ResidualReplay.chunk021 a checked020
  have checked022 : OptReplay.Before certDb a 81357 :=
    ResidualReplay.chunk022 a checked021
  have checked023 : OptReplay.Before certDb a 83277 :=
    ResidualReplay.chunk023 a checked022
  have checked024 : OptReplay.Before certDb a 85197 :=
    ResidualReplay.chunk024 a checked023
  have checked025 : OptReplay.Before certDb a 87117 :=
    ResidualReplay.chunk025 a checked024
  have checked026 : OptReplay.Before certDb a 89357 :=
    ResidualReplay.chunk026 a checked025
  have checked027 : OptReplay.Before certDb a 91277 :=
    ResidualReplay.chunk027 a checked026
  have checked028 : OptReplay.Before certDb a 93197 :=
    ResidualReplay.chunk028 a checked027
  have checked029 : OptReplay.Before certDb a 94797 :=
    ResidualReplay.chunk029 a checked028
  have checked030 : OptReplay.Before certDb a 96717 :=
    ResidualReplay.chunk030 a checked029
  have checked031 : OptReplay.Before certDb a 98637 :=
    ResidualReplay.chunk031 a checked030
  have checked032 : OptReplay.Before certDb a 100237 :=
    ResidualReplay.chunk032 a checked031
  have checked033 : OptReplay.Before certDb a 101837 :=
    ResidualReplay.chunk033 a checked032
  have checked034 : OptReplay.Before certDb a 103437 :=
    ResidualReplay.chunk034 a checked033
  have checked035 : OptReplay.Before certDb a 105357 :=
    ResidualReplay.chunk035 a checked034
  have checked036 : OptReplay.Before certDb a 108237 :=
    ResidualReplay.chunk036 a checked035
  have checked037 : OptReplay.Before certDb a 110477 :=
    ResidualReplay.chunk037 a checked036
  have checked038 : OptReplay.Before certDb a 112397 :=
    ResidualReplay.chunk038 a checked037
  have checked039 : OptReplay.Before certDb a 114317 :=
    ResidualReplay.chunk039 a checked038
  have checked040 : OptReplay.Before certDb a 116237 :=
    ResidualReplay.chunk040 a checked039
  have checked041 : OptReplay.Before certDb a 118157 :=
    ResidualReplay.chunk041 a checked040
  have checked042 : OptReplay.Before certDb a 120077 :=
    ResidualReplay.chunk042 a checked041
  have checked043 : OptReplay.Before certDb a 121997 :=
    ResidualReplay.chunk043 a checked042
  have checked044 : OptReplay.Before certDb a 123917 :=
    ResidualReplay.chunk044 a checked043
  have checked045 : OptReplay.Before certDb a 125837 :=
    ResidualReplay.chunk045 a checked044
  have checked046 : OptReplay.Before certDb a 127757 :=
    ResidualReplay.chunk046 a checked045
  have checked047 : OptReplay.Before certDb a 129357 :=
    ResidualReplay.chunk047 a checked046
  have checked048 : OptReplay.Before certDb a 131277 :=
    ResidualReplay.chunk048 a checked047
  have checked049 : OptReplay.Before certDb a 133197 :=
    ResidualReplay.chunk049 a checked048
  have checked050 : OptReplay.Before certDb a 135117 :=
    ResidualReplay.chunk050 a checked049
  have checked051 : OptReplay.Before certDb a 136717 :=
    ResidualReplay.chunk051 a checked050
  have checked052 : OptReplay.Before certDb a 138317 :=
    ResidualReplay.chunk052 a checked051
  have checked053 : OptReplay.Before certDb a 140237 :=
    ResidualReplay.chunk053 a checked052
  have checked054 : OptReplay.Before certDb a 142157 :=
    ResidualReplay.chunk054 a checked053
  have checked055 : OptReplay.Before certDb a 144077 :=
    ResidualReplay.chunk055 a checked054
  have checked056 : OptReplay.Before certDb a 145997 :=
    ResidualReplay.chunk056 a checked055
  have checked057 : OptReplay.Before certDb a 147917 :=
    ResidualReplay.chunk057 a checked056
  have checked058 : OptReplay.Before certDb a 149837 :=
    ResidualReplay.chunk058 a checked057
  have checked059 : OptReplay.Before certDb a 151757 :=
    ResidualReplay.chunk059 a checked058
  have checked060 : OptReplay.Before certDb a 153357 :=
    ResidualReplay.chunk060 a checked059
  have checked061 : OptReplay.Before certDb a 154957 :=
    ResidualReplay.chunk061 a checked060
  have checked062 : OptReplay.Before certDb a 156877 :=
    ResidualReplay.chunk062 a checked061
  have checked063 : OptReplay.Before certDb a 158477 :=
    ResidualReplay.chunk063 a checked062
  have checked064 : OptReplay.Before certDb a 160397 :=
    ResidualReplay.chunk064 a checked063
  have checked065 : OptReplay.Before certDb a 162317 :=
    ResidualReplay.chunk065 a checked064
  have checked066 : OptReplay.Before certDb a 163917 :=
    ResidualReplay.chunk066 a checked065
  have checked067 : OptReplay.Before certDb a 165517 :=
    ResidualReplay.chunk067 a checked066
  have checked068 : OptReplay.Before certDb a 167117 :=
    ResidualReplay.chunk068 a checked067
  have checked069 : OptReplay.Before certDb a 170317 :=
    ResidualReplay.chunk069 a checked068
  have checked070 : OptReplay.Before certDb a 172557 :=
    ResidualReplay.chunk070 a checked069
  have checked071 : OptReplay.Before certDb a 174477 :=
    ResidualReplay.chunk071 a checked070
  have checked072 : OptReplay.Before certDb a 176397 :=
    ResidualReplay.chunk072 a checked071
  have checked073 : OptReplay.Before certDb a 178317 :=
    ResidualReplay.chunk073 a checked072
  have checked074 : OptReplay.Before certDb a 180237 :=
    ResidualReplay.chunk074 a checked073
  have checked075 : OptReplay.Before certDb a 182157 :=
    ResidualReplay.chunk075 a checked074
  have checked076 : OptReplay.Before certDb a 184077 :=
    ResidualReplay.chunk076 a checked075
  have checked077 : OptReplay.Before certDb a 185997 :=
    ResidualReplay.chunk077 a checked076
  have checked078 : OptReplay.Before certDb a 187917 :=
    ResidualReplay.chunk078 a checked077
  have checked079 : OptReplay.Before certDb a 189837 :=
    ResidualReplay.chunk079 a checked078
  have checked080 : OptReplay.Before certDb a 191757 :=
    ResidualReplay.chunk080 a checked079
  have checked081 : OptReplay.Before certDb a 193677 :=
    ResidualReplay.chunk081 a checked080
  have checked082 : OptReplay.Before certDb a 195917 :=
    ResidualReplay.chunk082 a checked081
  have checked083 : OptReplay.Before certDb a 198157 :=
    ResidualReplay.chunk083 a checked082
  have checked084 : OptReplay.Before certDb a 200397 :=
    ResidualReplay.chunk084 a checked083
  have checked085 : OptReplay.Before certDb a 202637 :=
    ResidualReplay.chunk085 a checked084
  have checked086 : OptReplay.Before certDb a 204877 :=
    ResidualReplay.chunk086 a checked085
  have checked087 : OptReplay.Before certDb a 207117 :=
    ResidualReplay.chunk087 a checked086
  have checked088 : OptReplay.Before certDb a 209037 :=
    ResidualReplay.chunk088 a checked087
  have checked089 : OptReplay.Before certDb a 210957 :=
    ResidualReplay.chunk089 a checked088
  have checked090 : OptReplay.Before certDb a 213197 :=
    ResidualReplay.chunk090 a checked089
  have checked091 : OptReplay.Before certDb a 215117 :=
    ResidualReplay.chunk091 a checked090
  have checked092 : OptReplay.Before certDb a 217357 :=
    ResidualReplay.chunk092 a checked091
  have checked093 : OptReplay.Before certDb a 219597 :=
    ResidualReplay.chunk093 a checked092
  have checked094 : OptReplay.Before certDb a 221837 :=
    ResidualReplay.chunk094 a checked093
  have checked095 : OptReplay.Before certDb a 225037 :=
    ResidualReplay.chunk095 a checked094
  have checked096 : OptReplay.Before certDb a 227277 :=
    ResidualReplay.chunk096 a checked095
  have checked097 : OptReplay.Before certDb a 229197 :=
    ResidualReplay.chunk097 a checked096
  have checked098 : OptReplay.Before certDb a 231437 :=
    ResidualReplay.chunk098 a checked097
  have checked099 : OptReplay.Before certDb a 233357 :=
    ResidualReplay.chunk099 a checked098
  have checked100 : OptReplay.Before certDb a 235277 :=
    ResidualReplay.chunk100 a checked099
  have checked101 : OptReplay.Before certDb a 237517 :=
    ResidualReplay.chunk101 a checked100
  have checked102 : OptReplay.Before certDb a 239437 :=
    ResidualReplay.chunk102 a checked101
  have checked103 : OptReplay.Before certDb a 241357 :=
    ResidualReplay.chunk103 a checked102
  have checked104 : OptReplay.Before certDb a 243597 :=
    ResidualReplay.chunk104 a checked103
  have checked105 : OptReplay.Before certDb a 245837 :=
    ResidualReplay.chunk105 a checked104
  have checked106 : OptReplay.Before certDb a 248077 :=
    ResidualReplay.chunk106 a checked105
  have checked107 : OptReplay.Before certDb a 249997 :=
    ResidualReplay.chunk107 a checked106
  have checked108 : OptReplay.Before certDb a 252237 :=
    ResidualReplay.chunk108 a checked107
  have checked109 : OptReplay.Before certDb a 254157 :=
    ResidualReplay.chunk109 a checked108
  have checked110 : OptReplay.Before certDb a 256077 :=
    ResidualReplay.chunk110 a checked109
  have checked111 : OptReplay.Before certDb a 257997 :=
    ResidualReplay.chunk111 a checked110
  have checked112 : OptReplay.Before certDb a 260237 :=
    ResidualReplay.chunk112 a checked111
  have checked113 : OptReplay.Before certDb a 262477 :=
    ResidualReplay.chunk113 a checked112
  have checked114 : OptReplay.Before certDb a 264397 :=
    ResidualReplay.chunk114 a checked113
  have checked115 : OptReplay.Before certDb a 266317 :=
    ResidualReplay.chunk115 a checked114
  have checked116 : OptReplay.Before certDb a 268237 :=
    ResidualReplay.chunk116 a checked115
  have checked117 : OptReplay.Before certDb a 269837 :=
    ResidualReplay.chunk117 a checked116
  have checked118 : OptReplay.Before certDb a 271437 :=
    ResidualReplay.chunk118 a checked117
  have checked119 : OptReplay.Before certDb a 273357 :=
    ResidualReplay.chunk119 a checked118
  have checked120 : OptReplay.Before certDb a 275277 :=
    ResidualReplay.chunk120 a checked119
  have checked121 : OptReplay.Before certDb a 277197 :=
    ResidualReplay.chunk121 a checked120
  have checked122 : OptReplay.Before certDb a 279437 :=
    ResidualReplay.chunk122 a checked121
  have checked123 : OptReplay.Before certDb a 281677 :=
    ResidualReplay.chunk123 a checked122
  have checked124 : OptReplay.Before certDb a 283597 :=
    ResidualReplay.chunk124 a checked123
  have checked125 : OptReplay.Before certDb a 285517 :=
    ResidualReplay.chunk125 a checked124
  have checked126 : OptReplay.Before certDb a 287437 :=
    ResidualReplay.chunk126 a checked125
  have checked127 : OptReplay.Before certDb a 289357 :=
    ResidualReplay.chunk127 a checked126
  have checked128 : OptReplay.Before certDb a 291277 :=
    ResidualReplay.chunk128 a checked127
  have checked129 : OptReplay.Before certDb a 293197 :=
    ResidualReplay.chunk129 a checked128
  have checked130 : OptReplay.Before certDb a 294797 :=
    ResidualReplay.chunk130 a checked129
  have checked131 : OptReplay.Before certDb a 296717 :=
    ResidualReplay.chunk131 a checked130
  have checked132 : OptReplay.Before certDb a 298637 :=
    ResidualReplay.chunk132 a checked131
  have checked133 : OptReplay.Before certDb a 300237 :=
    ResidualReplay.chunk133 a checked132
  have checked134 : OptReplay.Before certDb a 302157 :=
    ResidualReplay.chunk134 a checked133
  have checked135 : OptReplay.Before certDb a 303757 :=
    ResidualReplay.chunk135 a checked134
  have checked136 : OptReplay.Before certDb a 305677 :=
    ResidualReplay.chunk136 a checked135
  have checked137 : OptReplay.Before certDb a 307597 :=
    ResidualReplay.chunk137 a checked136
  have checked138 : OptReplay.Before certDb a 309517 :=
    ResidualReplay.chunk138 a checked137
  have checked139 : OptReplay.Before certDb a 311117 :=
    ResidualReplay.chunk139 a checked138
  have checked140 : OptReplay.Before certDb a 313037 :=
    ResidualReplay.chunk140 a checked139
  have checked141 : OptReplay.Before certDb a 314957 :=
    ResidualReplay.chunk141 a checked140
  have checked142 : OptReplay.Before certDb a 316877 :=
    ResidualReplay.chunk142 a checked141
  have checked143 : OptReplay.Before certDb a 318477 :=
    ResidualReplay.chunk143 a checked142
  have checked144 : OptReplay.Before certDb a 320077 :=
    ResidualReplay.chunk144 a checked143
  have checked145 : OptReplay.Before certDb a 321677 :=
    ResidualReplay.chunk145 a checked144
  have checked146 : OptReplay.Before certDb a 323277 :=
    ResidualReplay.chunk146 a checked145
  have checked147 : OptReplay.Before certDb a 324877 :=
    ResidualReplay.chunk147 a checked146
  have checked148 : OptReplay.Before certDb a 326477 :=
    ResidualReplay.chunk148 a checked147
  have checked149 : OptReplay.Before certDb a 327757 :=
    ResidualReplay.chunk149 a checked148
  have checked150 : OptReplay.Before certDb a 329357 :=
    ResidualReplay.chunk150 a checked149
  have checked151 : OptReplay.Before certDb a 330957 :=
    ResidualReplay.chunk151 a checked150
  have checked152 : OptReplay.Before certDb a 332557 :=
    ResidualReplay.chunk152 a checked151
  have checked153 : OptReplay.Before certDb a 334157 :=
    ResidualReplay.chunk153 a checked152
  have checked154 : OptReplay.Before certDb a 335757 :=
    ResidualReplay.chunk154 a checked153
  have checked155 : OptReplay.Before certDb a 338637 :=
    ResidualReplay.chunk155 a checked154
  have checked156 : OptReplay.Before certDb a 341517 :=
    ResidualReplay.chunk156 a checked155
  have checked157 : OptReplay.Before certDb a 343117 :=
    ResidualReplay.chunk157 a checked156
  have checked158 : OptReplay.Before certDb a 344717 :=
    ResidualReplay.chunk158 a checked157
  have checked159 : OptReplay.Before certDb a 346317 :=
    ResidualReplay.chunk159 a checked158
  have checked160 : OptReplay.Before certDb a 347917 :=
    ResidualReplay.chunk160 a checked159
  have checked161 : OptReplay.Before certDb a 349517 :=
    ResidualReplay.chunk161 a checked160
  have checked162 : OptReplay.Before certDb a 350797 :=
    ResidualReplay.chunk162 a checked161
  have checked163 : OptReplay.Before certDb a 352077 :=
    ResidualReplay.chunk163 a checked162
  have checked164 : OptReplay.Before certDb a 352681 :=
    ResidualReplay.chunk164 a checked163
  have empty := checked164 352680 (by decide +kernel)
  have zero : certDb 352680 = 0 := by decide +kernel
  rw [zero] at empty
  obtain ⟨l,bit,_⟩ := empty
  simp at bit

example : (∀ a : Nat → Bool, Weight55Exterior.Model a → ¬ Weight55Switch.Anchored a → ExteriorCellExclusions.Remaining a) := solution

#print axioms solution
