-- Prove2me | solution 1 for cert246Data.right_transforms_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:25:49.422451+00:00
-- url     : https://prove2.me/submissions/6074c50a-dee4-4998-a2f2-e93c13d4bfee

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000
set_option maxHeartbeats 6000000
private theorem check0 : CertRhsTransformBlockCorrect 0 := by exact Eq.refl true
private theorem check1 : CertRhsTransformBlockCorrect 1 := by exact Eq.refl true
private theorem check2 : CertRhsTransformBlockCorrect 2 := by exact Eq.refl true
private theorem check3 : CertRhsTransformBlockCorrect 3 := by exact Eq.refl true
private theorem check4 : CertRhsTransformBlockCorrect 4 := by exact Eq.refl true
private theorem check5 : CertRhsTransformBlockCorrect 5 := by exact Eq.refl true
private theorem check6 : CertRhsTransformBlockCorrect 6 := by exact Eq.refl true
private theorem check7 : CertRhsTransformBlockCorrect 7 := by exact Eq.refl true
private theorem check8 : CertRhsTransformBlockCorrect 8 := by exact Eq.refl true
private theorem check9 : CertRhsTransformBlockCorrect 9 := by exact Eq.refl true
private theorem check10 : CertRhsTransformBlockCorrect 10 := by exact Eq.refl true
private theorem check11 : CertRhsTransformBlockCorrect 11 := by exact Eq.refl true
private theorem check12 : CertRhsTransformBlockCorrect 12 := by exact Eq.refl true
private theorem check13 : CertRhsTransformBlockCorrect 13 := by exact Eq.refl true
private theorem check14 : CertRhsTransformBlockCorrect 14 := by exact Eq.refl true
private theorem check15 : CertRhsTransformBlockCorrect 15 := by exact Eq.refl true
private theorem check16 : CertRhsTransformBlockCorrect 16 := by exact Eq.refl true
private theorem check17 : CertRhsTransformBlockCorrect 17 := by exact Eq.refl true
private theorem check18 : CertRhsTransformBlockCorrect 18 := by exact Eq.refl true
private theorem check19 : CertRhsTransformBlockCorrect 19 := by exact Eq.refl true
private theorem check20 : CertRhsTransformBlockCorrect 20 := by exact Eq.refl true
private theorem check21 : CertRhsTransformBlockCorrect 21 := by exact Eq.refl true
private theorem check22 : CertRhsTransformBlockCorrect 22 := by exact Eq.refl true
private theorem check23 : CertRhsTransformBlockCorrect 23 := by exact Eq.refl true
private theorem check24 : CertRhsTransformBlockCorrect 24 := by exact Eq.refl true
private theorem check25 : CertRhsTransformBlockCorrect 25 := by exact Eq.refl true
private theorem check26 : CertRhsTransformBlockCorrect 26 := by exact Eq.refl true
private theorem check27 : CertRhsTransformBlockCorrect 27 := by exact Eq.refl true
private theorem check28 : CertRhsTransformBlockCorrect 28 := by exact Eq.refl true
private theorem check29 : CertRhsTransformBlockCorrect 29 := by exact Eq.refl true
private theorem check30 : CertRhsTransformBlockCorrect 30 := by exact Eq.refl true
private theorem check31 : CertRhsTransformBlockCorrect 31 := by exact Eq.refl true
private theorem check32 : CertRhsTransformBlockCorrect 32 := by exact Eq.refl true
private theorem check33 : CertRhsTransformBlockCorrect 33 := by exact Eq.refl true
private theorem check34 : CertRhsTransformBlockCorrect 34 := by exact Eq.refl true
private theorem check35 : CertRhsTransformBlockCorrect 35 := by exact Eq.refl true
private theorem check36 : CertRhsTransformBlockCorrect 36 := by exact Eq.refl true
private theorem check37 : CertRhsTransformBlockCorrect 37 := by exact Eq.refl true
private theorem check38 : CertRhsTransformBlockCorrect 38 := by exact Eq.refl true
private theorem check39 : CertRhsTransformBlockCorrect 39 := by exact Eq.refl true
private theorem check40 : CertRhsTransformBlockCorrect 40 := by exact Eq.refl true
private theorem check41 : CertRhsTransformBlockCorrect 41 := by exact Eq.refl true
private theorem check42 : CertRhsTransformBlockCorrect 42 := by exact Eq.refl true
private theorem check43 : CertRhsTransformBlockCorrect 43 := by exact Eq.refl true
private theorem check44 : CertRhsTransformBlockCorrect 44 := by exact Eq.refl true
private theorem check45 : CertRhsTransformBlockCorrect 45 := by exact Eq.refl true
private theorem check46 : CertRhsTransformBlockCorrect 46 := by exact Eq.refl true
private theorem check47 : CertRhsTransformBlockCorrect 47 := by exact Eq.refl true
private theorem check48 : CertRhsTransformBlockCorrect 48 := by exact Eq.refl true
private theorem check49 : CertRhsTransformBlockCorrect 49 := by exact Eq.refl true
private theorem check50 : CertRhsTransformBlockCorrect 50 := by exact Eq.refl true
private theorem check51 : CertRhsTransformBlockCorrect 51 := by exact Eq.refl true
private theorem check52 : CertRhsTransformBlockCorrect 52 := by exact Eq.refl true
private theorem check53 : CertRhsTransformBlockCorrect 53 := by exact Eq.refl true
private theorem check54 : CertRhsTransformBlockCorrect 54 := by exact Eq.refl true
private theorem check55 : CertRhsTransformBlockCorrect 55 := by exact Eq.refl true
private theorem check56 : CertRhsTransformBlockCorrect 56 := by exact Eq.refl true
private theorem check57 : CertRhsTransformBlockCorrect 57 := by exact Eq.refl true
private theorem check58 : CertRhsTransformBlockCorrect 58 := by exact Eq.refl true
private theorem check59 : CertRhsTransformBlockCorrect 59 := by exact Eq.refl true
private theorem check60 : CertRhsTransformBlockCorrect 60 := by exact Eq.refl true
private theorem check61 : CertRhsTransformBlockCorrect 61 := by exact Eq.refl true
private theorem check62 : CertRhsTransformBlockCorrect 62 := by exact Eq.refl true
private theorem check63 : CertRhsTransformBlockCorrect 63 := by exact Eq.refl true
private theorem check64 : CertRhsTransformBlockCorrect 64 := by exact Eq.refl true
private theorem check65 : CertRhsTransformBlockCorrect 65 := by exact Eq.refl true
private theorem check66 : CertRhsTransformBlockCorrect 66 := by exact Eq.refl true
private theorem check67 : CertRhsTransformBlockCorrect 67 := by exact Eq.refl true
private theorem check68 : CertRhsTransformBlockCorrect 68 := by exact Eq.refl true
private theorem check69 : CertRhsTransformBlockCorrect 69 := by exact Eq.refl true
private theorem check70 : CertRhsTransformBlockCorrect 70 := by exact Eq.refl true
private theorem check71 : CertRhsTransformBlockCorrect 71 := by exact Eq.refl true
private theorem check72 : CertRhsTransformBlockCorrect 72 := by exact Eq.refl true
private theorem check73 : CertRhsTransformBlockCorrect 73 := by exact Eq.refl true
private theorem check74 : CertRhsTransformBlockCorrect 74 := by exact Eq.refl true
private theorem check75 : CertRhsTransformBlockCorrect 75 := by exact Eq.refl true
private theorem check76 : CertRhsTransformBlockCorrect 76 := by exact Eq.refl true
private theorem check77 : CertRhsTransformBlockCorrect 77 := by exact Eq.refl true
private theorem check78 : CertRhsTransformBlockCorrect 78 := by exact Eq.refl true
private theorem check79 : CertRhsTransformBlockCorrect 79 := by exact Eq.refl true
private theorem check80 : CertRhsTransformBlockCorrect 80 := by exact Eq.refl true
private theorem check81 : CertRhsTransformBlockCorrect 81 := by exact Eq.refl true
private theorem check82 : CertRhsTransformBlockCorrect 82 := by exact Eq.refl true
private theorem check83 : CertRhsTransformBlockCorrect 83 := by exact Eq.refl true
private theorem check84 : CertRhsTransformBlockCorrect 84 := by exact Eq.refl true
private theorem check85 : CertRhsTransformBlockCorrect 85 := by exact Eq.refl true
private theorem check86 : CertRhsTransformBlockCorrect 86 := by exact Eq.refl true
private theorem check87 : CertRhsTransformBlockCorrect 87 := by exact Eq.refl true
private theorem check88 : CertRhsTransformBlockCorrect 88 := by exact Eq.refl true
private theorem check89 : CertRhsTransformBlockCorrect 89 := by exact Eq.refl true
private theorem check90 : CertRhsTransformBlockCorrect 90 := by exact Eq.refl true
private theorem check91 : CertRhsTransformBlockCorrect 91 := by exact Eq.refl true
private theorem check92 : CertRhsTransformBlockCorrect 92 := by exact Eq.refl true
private theorem check93 : CertRhsTransformBlockCorrect 93 := by exact Eq.refl true
private theorem check94 : CertRhsTransformBlockCorrect 94 := by exact Eq.refl true
private theorem check95 : CertRhsTransformBlockCorrect 95 := by exact Eq.refl true
private theorem check96 : CertRhsTransformBlockCorrect 96 := by exact Eq.refl true
private theorem check97 : CertRhsTransformBlockCorrect 97 := by exact Eq.refl true
private theorem check98 : CertRhsTransformBlockCorrect 98 := by exact Eq.refl true
private theorem check99 : CertRhsTransformBlockCorrect 99 := by exact Eq.refl true
private theorem check100 : CertRhsTransformBlockCorrect 100 := by exact Eq.refl true
private theorem check101 : CertRhsTransformBlockCorrect 101 := by exact Eq.refl true
private theorem check102 : CertRhsTransformBlockCorrect 102 := by exact Eq.refl true
private theorem check103 : CertRhsTransformBlockCorrect 103 := by exact Eq.refl true
private theorem check104 : CertRhsTransformBlockCorrect 104 := by exact Eq.refl true
private theorem check105 : CertRhsTransformBlockCorrect 105 := by exact Eq.refl true
private theorem check106 : CertRhsTransformBlockCorrect 106 := by exact Eq.refl true
private theorem check107 : CertRhsTransformBlockCorrect 107 := by exact Eq.refl true
private theorem check108 : CertRhsTransformBlockCorrect 108 := by exact Eq.refl true
private theorem check109 : CertRhsTransformBlockCorrect 109 := by exact Eq.refl true
private theorem check110 : CertRhsTransformBlockCorrect 110 := by exact Eq.refl true
private theorem check111 : CertRhsTransformBlockCorrect 111 := by exact Eq.refl true
private theorem check112 : CertRhsTransformBlockCorrect 112 := by exact Eq.refl true
private theorem check113 : CertRhsTransformBlockCorrect 113 := by exact Eq.refl true
private theorem check114 : CertRhsTransformBlockCorrect 114 := by exact Eq.refl true
private theorem check115 : CertRhsTransformBlockCorrect 115 := by exact Eq.refl true
private theorem check116 : CertRhsTransformBlockCorrect 116 := by exact Eq.refl true
private theorem check117 : CertRhsTransformBlockCorrect 117 := by exact Eq.refl true
private theorem check118 : CertRhsTransformBlockCorrect 118 := by exact Eq.refl true
private theorem check119 : CertRhsTransformBlockCorrect 119 := by exact Eq.refl true
private theorem check120 : CertRhsTransformBlockCorrect 120 := by exact Eq.refl true
private theorem check121 : CertRhsTransformBlockCorrect 121 := by exact Eq.refl true
private theorem check122 : CertRhsTransformBlockCorrect 122 := by exact Eq.refl true
private theorem check123 : CertRhsTransformBlockCorrect 123 := by exact Eq.refl true
private theorem check124 : CertRhsTransformBlockCorrect 124 := by exact Eq.refl true
private theorem check125 : CertRhsTransformBlockCorrect 125 := by exact Eq.refl true
private theorem check126 : CertRhsTransformBlockCorrect 126 := by exact Eq.refl true
private theorem check127 : CertRhsTransformBlockCorrect 127 := by exact Eq.refl true
private theorem check128 : CertRhsTransformBlockCorrect 128 := by exact Eq.refl true
private theorem check129 : CertRhsTransformBlockCorrect 129 := by exact Eq.refl true
private theorem check130 : CertRhsTransformBlockCorrect 130 := by exact Eq.refl true
private theorem check131 : CertRhsTransformBlockCorrect 131 := by exact Eq.refl true
private theorem check132 : CertRhsTransformBlockCorrect 132 := by exact Eq.refl true
private theorem check133 : CertRhsTransformBlockCorrect 133 := by exact Eq.refl true
private theorem check134 : CertRhsTransformBlockCorrect 134 := by exact Eq.refl true
private theorem check135 : CertRhsTransformBlockCorrect 135 := by exact Eq.refl true
private theorem check136 : CertRhsTransformBlockCorrect 136 := by exact Eq.refl true
private theorem check137 : CertRhsTransformBlockCorrect 137 := by exact Eq.refl true
private theorem check138 : CertRhsTransformBlockCorrect 138 := by exact Eq.refl true
private theorem check139 : CertRhsTransformBlockCorrect 139 := by exact Eq.refl true
private theorem check140 : CertRhsTransformBlockCorrect 140 := by exact Eq.refl true
private theorem check141 : CertRhsTransformBlockCorrect 141 := by exact Eq.refl true
private theorem check142 : CertRhsTransformBlockCorrect 142 := by exact Eq.refl true
private theorem check143 : CertRhsTransformBlockCorrect 143 := by exact Eq.refl true
private theorem check144 : CertRhsTransformBlockCorrect 144 := by exact Eq.refl true
private theorem check145 : CertRhsTransformBlockCorrect 145 := by exact Eq.refl true
private theorem check146 : CertRhsTransformBlockCorrect 146 := by exact Eq.refl true
private theorem check147 : CertRhsTransformBlockCorrect 147 := by exact Eq.refl true
private theorem check148 : CertRhsTransformBlockCorrect 148 := by exact Eq.refl true
private theorem check149 : CertRhsTransformBlockCorrect 149 := by exact Eq.refl true
private theorem check150 : CertRhsTransformBlockCorrect 150 := by exact Eq.refl true
private theorem check151 : CertRhsTransformBlockCorrect 151 := by exact Eq.refl true
private theorem check152 : CertRhsTransformBlockCorrect 152 := by exact Eq.refl true
private theorem check153 : CertRhsTransformBlockCorrect 153 := by exact Eq.refl true
private theorem check154 : CertRhsTransformBlockCorrect 154 := by exact Eq.refl true
private theorem check155 : CertRhsTransformBlockCorrect 155 := by exact Eq.refl true
private theorem check156 : CertRhsTransformBlockCorrect 156 := by exact Eq.refl true
private theorem check157 : CertRhsTransformBlockCorrect 157 := by exact Eq.refl true
private theorem check158 : CertRhsTransformBlockCorrect 158 := by exact Eq.refl true
private theorem check159 : CertRhsTransformBlockCorrect 159 := by exact Eq.refl true
private theorem check160 : CertRhsTransformBlockCorrect 160 := by exact Eq.refl true
private theorem check161 : CertRhsTransformBlockCorrect 161 := by exact Eq.refl true
private theorem check162 : CertRhsTransformBlockCorrect 162 := by exact Eq.refl true
private theorem check163 : CertRhsTransformBlockCorrect 163 := by exact Eq.refl true
private theorem check164 : CertRhsTransformBlockCorrect 164 := by exact Eq.refl true
private theorem check165 : CertRhsTransformBlockCorrect 165 := by exact Eq.refl true
private theorem check166 : CertRhsTransformBlockCorrect 166 := by exact Eq.refl true
private theorem check167 : CertRhsTransformBlockCorrect 167 := by exact Eq.refl true
private theorem check168 : CertRhsTransformBlockCorrect 168 := by exact Eq.refl true
private theorem check169 : CertRhsTransformBlockCorrect 169 := by exact Eq.refl true
private theorem check170 : CertRhsTransformBlockCorrect 170 := by exact Eq.refl true
private theorem check171 : CertRhsTransformBlockCorrect 171 := by exact Eq.refl true
private theorem check172 : CertRhsTransformBlockCorrect 172 := by exact Eq.refl true
private theorem check173 : CertRhsTransformBlockCorrect 173 := by exact Eq.refl true
private theorem check174 : CertRhsTransformBlockCorrect 174 := by exact Eq.refl true
private theorem check175 : CertRhsTransformBlockCorrect 175 := by exact Eq.refl true
private theorem check176 : CertRhsTransformBlockCorrect 176 := by exact Eq.refl true
private theorem check177 : CertRhsTransformBlockCorrect 177 := by exact Eq.refl true
private theorem check178 : CertRhsTransformBlockCorrect 178 := by exact Eq.refl true
private theorem check179 : CertRhsTransformBlockCorrect 179 := by exact Eq.refl true
private theorem check180 : CertRhsTransformBlockCorrect 180 := by exact Eq.refl true
private theorem check181 : CertRhsTransformBlockCorrect 181 := by exact Eq.refl true
private theorem check182 : CertRhsTransformBlockCorrect 182 := by exact Eq.refl true
private theorem check183 : CertRhsTransformBlockCorrect 183 := by exact Eq.refl true
private theorem check184 : CertRhsTransformBlockCorrect 184 := by exact Eq.refl true
private theorem check185 : CertRhsTransformBlockCorrect 185 := by exact Eq.refl true
private theorem check186 : CertRhsTransformBlockCorrect 186 := by exact Eq.refl true
private theorem check187 : CertRhsTransformBlockCorrect 187 := by exact Eq.refl true
private theorem check188 : CertRhsTransformBlockCorrect 188 := by exact Eq.refl true
private theorem check189 : CertRhsTransformBlockCorrect 189 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 190) : CertRhsTransformBlockCorrect i := by
  interval_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87
  · exact check88
  · exact check89
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
  · exact check95
  · exact check96
  · exact check97
  · exact check98
  · exact check99
  · exact check100
  · exact check101
  · exact check102
  · exact check103
  · exact check104
  · exact check105
  · exact check106
  · exact check107
  · exact check108
  · exact check109
  · exact check110
  · exact check111
  · exact check112
  · exact check113
  · exact check114
  · exact check115
  · exact check116
  · exact check117
  · exact check118
  · exact check119
  · exact check120
  · exact check121
  · exact check122
  · exact check123
  · exact check124
  · exact check125
  · exact check126
  · exact check127
  · exact check128
  · exact check129
  · exact check130
  · exact check131
  · exact check132
  · exact check133
  · exact check134
  · exact check135
  · exact check136
  · exact check137
  · exact check138
  · exact check139
  · exact check140
  · exact check141
  · exact check142
  · exact check143
  · exact check144
  · exact check145
  · exact check146
  · exact check147
  · exact check148
  · exact check149
  · exact check150
  · exact check151
  · exact check152
  · exact check153
  · exact check154
  · exact check155
  · exact check156
  · exact check157
  · exact check158
  · exact check159
  · exact check160
  · exact check161
  · exact check162
  · exact check163
  · exact check164
  · exact check165
  · exact check166
  · exact check167
  · exact check168
  · exact check169
  · exact check170
  · exact check171
  · exact check172
  · exact check173
  · exact check174
  · exact check175
  · exact check176
  · exact check177
  · exact check178
  · exact check179
  · exact check180
  · exact check181
  · exact check182
  · exact check183
  · exact check184
  · exact check185
  · exact check186
  · exact check187
  · exact check188
  · exact check189
