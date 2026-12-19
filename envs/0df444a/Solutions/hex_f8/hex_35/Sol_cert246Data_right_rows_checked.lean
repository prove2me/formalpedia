-- Prove2me | solution 1 for cert246Data.right_rows_checked
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:25:09.60158+00:00
-- url     : https://prove2.me/submissions/c5a97b31-22e9-42aa-abd4-f5ab75918f73

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps.Gap246
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000
set_option maxHeartbeats 6000000
private theorem check0 : CertRhsRowCorrect 0 := by exact Eq.refl true
private theorem check1 : CertRhsRowCorrect 1 := by exact Eq.refl true
private theorem check2 : CertRhsRowCorrect 2 := by exact Eq.refl true
private theorem check3 : CertRhsRowCorrect 3 := by exact Eq.refl true
private theorem check4 : CertRhsRowCorrect 4 := by exact Eq.refl true
private theorem check5 : CertRhsRowCorrect 5 := by exact Eq.refl true
private theorem check6 : CertRhsRowCorrect 6 := by exact Eq.refl true
private theorem check7 : CertRhsRowCorrect 7 := by exact Eq.refl true
private theorem check8 : CertRhsRowCorrect 8 := by exact Eq.refl true
private theorem check9 : CertRhsRowCorrect 9 := by exact Eq.refl true
private theorem check10 : CertRhsRowCorrect 10 := by exact Eq.refl true
private theorem check11 : CertRhsRowCorrect 11 := by exact Eq.refl true
private theorem check12 : CertRhsRowCorrect 12 := by exact Eq.refl true
private theorem check13 : CertRhsRowCorrect 13 := by exact Eq.refl true
private theorem check14 : CertRhsRowCorrect 14 := by exact Eq.refl true
private theorem check15 : CertRhsRowCorrect 15 := by exact Eq.refl true
private theorem check16 : CertRhsRowCorrect 16 := by exact Eq.refl true
private theorem check17 : CertRhsRowCorrect 17 := by exact Eq.refl true
private theorem check18 : CertRhsRowCorrect 18 := by exact Eq.refl true
private theorem check19 : CertRhsRowCorrect 19 := by exact Eq.refl true
private theorem check20 : CertRhsRowCorrect 20 := by exact Eq.refl true
private theorem check21 : CertRhsRowCorrect 21 := by exact Eq.refl true
private theorem check22 : CertRhsRowCorrect 22 := by exact Eq.refl true
private theorem check23 : CertRhsRowCorrect 23 := by exact Eq.refl true
private theorem check24 : CertRhsRowCorrect 24 := by exact Eq.refl true
private theorem check25 : CertRhsRowCorrect 25 := by exact Eq.refl true
private theorem check26 : CertRhsRowCorrect 26 := by exact Eq.refl true
private theorem check27 : CertRhsRowCorrect 27 := by exact Eq.refl true
private theorem check28 : CertRhsRowCorrect 28 := by exact Eq.refl true
private theorem check29 : CertRhsRowCorrect 29 := by exact Eq.refl true
private theorem check30 : CertRhsRowCorrect 30 := by exact Eq.refl true
private theorem check31 : CertRhsRowCorrect 31 := by exact Eq.refl true
private theorem check32 : CertRhsRowCorrect 32 := by exact Eq.refl true
private theorem check33 : CertRhsRowCorrect 33 := by exact Eq.refl true
private theorem check34 : CertRhsRowCorrect 34 := by exact Eq.refl true
private theorem check35 : CertRhsRowCorrect 35 := by exact Eq.refl true
private theorem check36 : CertRhsRowCorrect 36 := by exact Eq.refl true
private theorem check37 : CertRhsRowCorrect 37 := by exact Eq.refl true
private theorem check38 : CertRhsRowCorrect 38 := by exact Eq.refl true
private theorem check39 : CertRhsRowCorrect 39 := by exact Eq.refl true
private theorem check40 : CertRhsRowCorrect 40 := by exact Eq.refl true
private theorem check41 : CertRhsRowCorrect 41 := by exact Eq.refl true
private theorem check42 : CertRhsRowCorrect 42 := by exact Eq.refl true
private theorem check43 : CertRhsRowCorrect 43 := by exact Eq.refl true
private theorem check44 : CertRhsRowCorrect 44 := by exact Eq.refl true
private theorem check45 : CertRhsRowCorrect 45 := by exact Eq.refl true
private theorem check46 : CertRhsRowCorrect 46 := by exact Eq.refl true
private theorem check47 : CertRhsRowCorrect 47 := by exact Eq.refl true
private theorem check48 : CertRhsRowCorrect 48 := by exact Eq.refl true
private theorem check49 : CertRhsRowCorrect 49 := by exact Eq.refl true
private theorem check50 : CertRhsRowCorrect 50 := by exact Eq.refl true
private theorem check51 : CertRhsRowCorrect 51 := by exact Eq.refl true
private theorem check52 : CertRhsRowCorrect 52 := by exact Eq.refl true
private theorem check53 : CertRhsRowCorrect 53 := by exact Eq.refl true
private theorem check54 : CertRhsRowCorrect 54 := by exact Eq.refl true
private theorem check55 : CertRhsRowCorrect 55 := by exact Eq.refl true
private theorem check56 : CertRhsRowCorrect 56 := by exact Eq.refl true
private theorem check57 : CertRhsRowCorrect 57 := by exact Eq.refl true
private theorem check58 : CertRhsRowCorrect 58 := by exact Eq.refl true
private theorem check59 : CertRhsRowCorrect 59 := by exact Eq.refl true
private theorem check60 : CertRhsRowCorrect 60 := by exact Eq.refl true
private theorem check61 : CertRhsRowCorrect 61 := by exact Eq.refl true
private theorem check62 : CertRhsRowCorrect 62 := by exact Eq.refl true
private theorem check63 : CertRhsRowCorrect 63 := by exact Eq.refl true
private theorem check64 : CertRhsRowCorrect 64 := by exact Eq.refl true
private theorem check65 : CertRhsRowCorrect 65 := by exact Eq.refl true
private theorem check66 : CertRhsRowCorrect 66 := by exact Eq.refl true
private theorem check67 : CertRhsRowCorrect 67 := by exact Eq.refl true
private theorem check68 : CertRhsRowCorrect 68 := by exact Eq.refl true
private theorem check69 : CertRhsRowCorrect 69 := by exact Eq.refl true
private theorem check70 : CertRhsRowCorrect 70 := by exact Eq.refl true
private theorem check71 : CertRhsRowCorrect 71 := by exact Eq.refl true
private theorem check72 : CertRhsRowCorrect 72 := by exact Eq.refl true
private theorem check73 : CertRhsRowCorrect 73 := by exact Eq.refl true
private theorem check74 : CertRhsRowCorrect 74 := by exact Eq.refl true
private theorem check75 : CertRhsRowCorrect 75 := by exact Eq.refl true
private theorem check76 : CertRhsRowCorrect 76 := by exact Eq.refl true
private theorem check77 : CertRhsRowCorrect 77 := by exact Eq.refl true
private theorem check78 : CertRhsRowCorrect 78 := by exact Eq.refl true
private theorem check79 : CertRhsRowCorrect 79 := by exact Eq.refl true
private theorem check80 : CertRhsRowCorrect 80 := by exact Eq.refl true
private theorem check81 : CertRhsRowCorrect 81 := by exact Eq.refl true
private theorem check82 : CertRhsRowCorrect 82 := by exact Eq.refl true
private theorem check83 : CertRhsRowCorrect 83 := by exact Eq.refl true
private theorem check84 : CertRhsRowCorrect 84 := by exact Eq.refl true
private theorem check85 : CertRhsRowCorrect 85 := by exact Eq.refl true
private theorem check86 : CertRhsRowCorrect 86 := by exact Eq.refl true
private theorem check87 : CertRhsRowCorrect 87 := by exact Eq.refl true
private theorem check88 : CertRhsRowCorrect 88 := by exact Eq.refl true
private theorem check89 : CertRhsRowCorrect 89 := by exact Eq.refl true
private theorem check90 : CertRhsRowCorrect 90 := by exact Eq.refl true
private theorem check91 : CertRhsRowCorrect 91 := by exact Eq.refl true
private theorem check92 : CertRhsRowCorrect 92 := by exact Eq.refl true
private theorem check93 : CertRhsRowCorrect 93 := by exact Eq.refl true
private theorem check94 : CertRhsRowCorrect 94 := by exact Eq.refl true
private theorem check95 : CertRhsRowCorrect 95 := by exact Eq.refl true
private theorem check96 : CertRhsRowCorrect 96 := by exact Eq.refl true
private theorem check97 : CertRhsRowCorrect 97 := by exact Eq.refl true
private theorem check98 : CertRhsRowCorrect 98 := by exact Eq.refl true
private theorem check99 : CertRhsRowCorrect 99 := by exact Eq.refl true
private theorem check100 : CertRhsRowCorrect 100 := by exact Eq.refl true
private theorem check101 : CertRhsRowCorrect 101 := by exact Eq.refl true
private theorem check102 : CertRhsRowCorrect 102 := by exact Eq.refl true
private theorem check103 : CertRhsRowCorrect 103 := by exact Eq.refl true
private theorem check104 : CertRhsRowCorrect 104 := by exact Eq.refl true
private theorem check105 : CertRhsRowCorrect 105 := by exact Eq.refl true
private theorem check106 : CertRhsRowCorrect 106 := by exact Eq.refl true
private theorem check107 : CertRhsRowCorrect 107 := by exact Eq.refl true
private theorem check108 : CertRhsRowCorrect 108 := by exact Eq.refl true
private theorem check109 : CertRhsRowCorrect 109 := by exact Eq.refl true
private theorem check110 : CertRhsRowCorrect 110 := by exact Eq.refl true
private theorem check111 : CertRhsRowCorrect 111 := by exact Eq.refl true
private theorem check112 : CertRhsRowCorrect 112 := by exact Eq.refl true
private theorem check113 : CertRhsRowCorrect 113 := by exact Eq.refl true
private theorem check114 : CertRhsRowCorrect 114 := by exact Eq.refl true
private theorem check115 : CertRhsRowCorrect 115 := by exact Eq.refl true
private theorem check116 : CertRhsRowCorrect 116 := by exact Eq.refl true
private theorem check117 : CertRhsRowCorrect 117 := by exact Eq.refl true
private theorem check118 : CertRhsRowCorrect 118 := by exact Eq.refl true
private theorem check119 : CertRhsRowCorrect 119 := by exact Eq.refl true
private theorem check120 : CertRhsRowCorrect 120 := by exact Eq.refl true
private theorem check121 : CertRhsRowCorrect 121 := by exact Eq.refl true
private theorem check122 : CertRhsRowCorrect 122 := by exact Eq.refl true
private theorem check123 : CertRhsRowCorrect 123 := by exact Eq.refl true
private theorem check124 : CertRhsRowCorrect 124 := by exact Eq.refl true
private theorem check125 : CertRhsRowCorrect 125 := by exact Eq.refl true
private theorem check126 : CertRhsRowCorrect 126 := by exact Eq.refl true
private theorem check127 : CertRhsRowCorrect 127 := by exact Eq.refl true
private theorem check128 : CertRhsRowCorrect 128 := by exact Eq.refl true
private theorem check129 : CertRhsRowCorrect 129 := by exact Eq.refl true
private theorem check130 : CertRhsRowCorrect 130 := by exact Eq.refl true
private theorem check131 : CertRhsRowCorrect 131 := by exact Eq.refl true
private theorem check132 : CertRhsRowCorrect 132 := by exact Eq.refl true
private theorem check133 : CertRhsRowCorrect 133 := by exact Eq.refl true
private theorem check134 : CertRhsRowCorrect 134 := by exact Eq.refl true
private theorem check135 : CertRhsRowCorrect 135 := by exact Eq.refl true
private theorem check136 : CertRhsRowCorrect 136 := by exact Eq.refl true
private theorem check137 : CertRhsRowCorrect 137 := by exact Eq.refl true
private theorem check138 : CertRhsRowCorrect 138 := by exact Eq.refl true
private theorem check139 : CertRhsRowCorrect 139 := by exact Eq.refl true
private theorem check140 : CertRhsRowCorrect 140 := by exact Eq.refl true
private theorem check141 : CertRhsRowCorrect 141 := by exact Eq.refl true
private theorem check142 : CertRhsRowCorrect 142 := by exact Eq.refl true
private theorem check143 : CertRhsRowCorrect 143 := by exact Eq.refl true
private theorem check144 : CertRhsRowCorrect 144 := by exact Eq.refl true
private theorem check145 : CertRhsRowCorrect 145 := by exact Eq.refl true
private theorem check146 : CertRhsRowCorrect 146 := by exact Eq.refl true
private theorem check147 : CertRhsRowCorrect 147 := by exact Eq.refl true
private theorem check148 : CertRhsRowCorrect 148 := by exact Eq.refl true
private theorem check149 : CertRhsRowCorrect 149 := by exact Eq.refl true
private theorem check150 : CertRhsRowCorrect 150 := by exact Eq.refl true
private theorem check151 : CertRhsRowCorrect 151 := by exact Eq.refl true
private theorem check152 : CertRhsRowCorrect 152 := by exact Eq.refl true
private theorem check153 : CertRhsRowCorrect 153 := by exact Eq.refl true
private theorem check154 : CertRhsRowCorrect 154 := by exact Eq.refl true
private theorem check155 : CertRhsRowCorrect 155 := by exact Eq.refl true
private theorem check156 : CertRhsRowCorrect 156 := by exact Eq.refl true
private theorem check157 : CertRhsRowCorrect 157 := by exact Eq.refl true
private theorem check158 : CertRhsRowCorrect 158 := by exact Eq.refl true
private theorem check159 : CertRhsRowCorrect 159 := by exact Eq.refl true
private theorem check160 : CertRhsRowCorrect 160 := by exact Eq.refl true
private theorem check161 : CertRhsRowCorrect 161 := by exact Eq.refl true
private theorem check162 : CertRhsRowCorrect 162 := by exact Eq.refl true
private theorem check163 : CertRhsRowCorrect 163 := by exact Eq.refl true
private theorem check164 : CertRhsRowCorrect 164 := by exact Eq.refl true
private theorem check165 : CertRhsRowCorrect 165 := by exact Eq.refl true
private theorem check166 : CertRhsRowCorrect 166 := by exact Eq.refl true
private theorem check167 : CertRhsRowCorrect 167 := by exact Eq.refl true
private theorem check168 : CertRhsRowCorrect 168 := by exact Eq.refl true
private theorem check169 : CertRhsRowCorrect 169 := by exact Eq.refl true
private theorem check170 : CertRhsRowCorrect 170 := by exact Eq.refl true
private theorem check171 : CertRhsRowCorrect 171 := by exact Eq.refl true
theorem solution (i : ℕ) (hi : i < 172) : CertRhsRowCorrect i := by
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
