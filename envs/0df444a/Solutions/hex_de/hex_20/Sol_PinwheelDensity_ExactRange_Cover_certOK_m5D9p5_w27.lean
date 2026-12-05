-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w27
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:15.086901+00:00
-- url     : https://prove2.me/submissions/69718aff-2397-4e0d-a951-0cc3b4c81989

import Theorems.hex_88.hex_91.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w73
import Theorems.hex_0d.hex_33.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w74
import Theorems.hex_10.hex_d9.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w75
import Theorems.hex_67.hex_93.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w76
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_ad.hex_4b.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w27
namespace PinwheelDensity.ExactRange.Cover

private def selectChild (right : Bool) : BT → BT
  | .leaf w b => .leaf w b
  | .node l r => if right then r else l

private theorem child_valid (right : Bool) {t : BT} (h : btOK t = true) :
    btOK (selectChild right t) = true := by
  cases t with
  | leaf w b => exact h
  | node l r =>
    change (btOK l && btOK r) = true at h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    cases right with
    | false => exact hl
    | true => exact hr

private abbrev CertifiedTree := {t : BT // btOK t = true}

private def certificateChild (right : Bool) (tree : CertifiedTree) : CertifiedTree :=
  ⟨selectChild right tree.1, child_valid right tree.2⟩

private def certificatePair (l r : CertifiedTree) : CertifiedTree :=
  ⟨nd l.1 r.1, Bool.and_eq_true_iff.mpr ⟨l.2, r.2⟩⟩

set_option maxRecDepth 8000 in
theorem _root_.solution :
    btOK certM5D9p5W27 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW73, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w73⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild true tree4
  let tree7 : CertifiedTree := certificateChild true tree3
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificatePair tree6 tree8
  let tree10 : CertifiedTree := certificatePair tree5 tree9
  let tree11 : CertifiedTree := certificateChild true tree7
  let tree12 : CertifiedTree := certificateChild true tree0
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificateChild true tree14
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificatePair tree15 tree17
  let tree19 : CertifiedTree := certificatePair tree11 tree18
  let tree20 : CertifiedTree := certificatePair tree10 tree19
  let tree21 : CertifiedTree := certificateChild true tree16
  let tree22 : CertifiedTree := certificateChild true tree13
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificatePair tree21 tree23
  let tree25 : CertifiedTree := certificateChild true tree22
  let tree26 : CertifiedTree := certificateChild true tree12
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificateChild true tree27
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificatePair tree28 tree30
  let tree32 : CertifiedTree := certificatePair tree25 tree31
  let tree33 : CertifiedTree := certificatePair tree24 tree32
  let tree34 : CertifiedTree := certificatePair tree20 tree33
  let tree35 : CertifiedTree := certificateChild true tree29
  let tree36 : CertifiedTree := certificateChild true tree26
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificatePair tree35 tree37
  let tree39 : CertifiedTree := certificateChild true tree36
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificateChild true tree39
  let tree42 : CertifiedTree := ⟨certM5D9p5bW74, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w74⟩
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificatePair tree41 tree47
  let tree49 : CertifiedTree := certificatePair tree40 tree48
  let tree50 : CertifiedTree := certificatePair tree38 tree49
  let tree51 : CertifiedTree := certificateChild true tree46
  let tree52 : CertifiedTree := certificateChild true tree45
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild true tree52
  let tree55 : CertifiedTree := certificateChild false tree54
  let tree56 : CertifiedTree := certificatePair tree53 tree55
  let tree57 : CertifiedTree := certificatePair tree51 tree56
  let tree58 : CertifiedTree := certificateChild true tree54
  let tree59 : CertifiedTree := certificateChild true tree44
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificatePair tree58 tree61
  let tree63 : CertifiedTree := certificateChild true tree60
  let tree64 : CertifiedTree := certificateChild true tree59
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificatePair tree63 tree65
  let tree67 : CertifiedTree := certificatePair tree62 tree66
  let tree68 : CertifiedTree := certificatePair tree57 tree67
  let tree69 : CertifiedTree := certificatePair tree50 tree68
  let tree70 : CertifiedTree := certificatePair tree34 tree69
  let tree71 : CertifiedTree := certificateChild true tree64
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificateChild true tree71
  let tree74 : CertifiedTree := certificateChild true tree43
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificatePair tree73 tree77
  let tree79 : CertifiedTree := certificatePair tree72 tree78
  let tree80 : CertifiedTree := certificateChild true tree76
  let tree81 : CertifiedTree := certificateChild true tree75
  let tree82 : CertifiedTree := certificateChild false tree81
  let tree83 : CertifiedTree := certificateChild true tree81
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificatePair tree82 tree84
  let tree86 : CertifiedTree := certificatePair tree80 tree85
  let tree87 : CertifiedTree := certificatePair tree79 tree86
  let tree88 : CertifiedTree := certificateChild true tree83
  let tree89 : CertifiedTree := certificateChild true tree74
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificateChild false tree90
  let tree92 : CertifiedTree := certificateChild true tree90
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificatePair tree91 tree93
  let tree95 : CertifiedTree := certificatePair tree88 tree94
  let tree96 : CertifiedTree := certificateChild true tree92
  let tree97 : CertifiedTree := certificateChild true tree89
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificatePair tree96 tree98
  let tree100 : CertifiedTree := certificateChild true tree97
  let tree101 : CertifiedTree := certificatePair tree99 tree100
  let tree102 : CertifiedTree := certificatePair tree95 tree101
  let tree103 : CertifiedTree := certificatePair tree87 tree102
  let tree104 : CertifiedTree := certificateChild true tree42
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificateChild true tree107
  let tree110 : CertifiedTree := certificateChild true tree106
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificatePair tree109 tree111
  let tree113 : CertifiedTree := certificatePair tree108 tree112
  let tree114 : CertifiedTree := certificateChild true tree110
  let tree115 : CertifiedTree := certificateChild true tree105
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificatePair tree114 tree116
  let tree118 : CertifiedTree := certificatePair tree113 tree117
  let tree119 : CertifiedTree := certificateChild true tree115
  let tree120 : CertifiedTree := certificateChild true tree104
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificateChild true tree121
  let tree124 : CertifiedTree := certificateChild false tree123
  let tree125 : CertifiedTree := certificateChild true tree123
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificatePair tree124 tree126
  let tree128 : CertifiedTree := certificatePair tree122 tree127
  let tree129 : CertifiedTree := certificatePair tree119 tree128
  let tree130 : CertifiedTree := certificatePair tree118 tree129
  let tree131 : CertifiedTree := certificatePair tree103 tree130
  let tree132 : CertifiedTree := certificatePair tree70 tree131
  let tree133 : CertifiedTree := certificateChild true tree125
  let tree134 : CertifiedTree := certificateChild true tree120
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild true tree135
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificatePair tree136 tree138
  let tree140 : CertifiedTree := certificatePair tree133 tree139
  let tree141 : CertifiedTree := certificateChild true tree137
  let tree142 : CertifiedTree := certificateChild true tree134
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild true tree142
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificatePair tree143 tree145
  let tree147 : CertifiedTree := certificatePair tree141 tree146
  let tree148 : CertifiedTree := certificatePair tree140 tree147
  let tree149 : CertifiedTree := certificateChild true tree144
  let tree150 : CertifiedTree := ⟨certM5D9p5bW75, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w75⟩
  let tree151 : CertifiedTree := certificateChild false tree150
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificatePair tree149 tree154
  let tree156 : CertifiedTree := certificateChild true tree153
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificateChild true tree156
  let tree159 : CertifiedTree := certificateChild false tree158
  let tree160 : CertifiedTree := certificatePair tree157 tree159
  let tree161 : CertifiedTree := certificateChild true tree158
  let tree162 : CertifiedTree := certificateChild true tree152
  let tree163 : CertifiedTree := certificateChild false tree162
  let tree164 : CertifiedTree := certificateChild false tree163
  let tree165 : CertifiedTree := certificatePair tree161 tree164
  let tree166 : CertifiedTree := certificatePair tree160 tree165
  let tree167 : CertifiedTree := certificatePair tree155 tree166
  let tree168 : CertifiedTree := certificatePair tree148 tree167
  let tree169 : CertifiedTree := certificateChild true tree163
  let tree170 : CertifiedTree := certificateChild true tree162
  let tree171 : CertifiedTree := certificateChild false tree170
  let tree172 : CertifiedTree := certificateChild true tree170
  let tree173 : CertifiedTree := certificateChild false tree172
  let tree174 : CertifiedTree := certificatePair tree171 tree173
  let tree175 : CertifiedTree := certificatePair tree169 tree174
  let tree176 : CertifiedTree := certificateChild true tree172
  let tree177 : CertifiedTree := certificateChild true tree151
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificateChild false tree178
  let tree180 : CertifiedTree := certificatePair tree176 tree179
  let tree181 : CertifiedTree := certificatePair tree175 tree180
  let tree182 : CertifiedTree := certificateChild true tree178
  let tree183 : CertifiedTree := certificateChild true tree177
  let tree184 : CertifiedTree := certificateChild false tree183
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificateChild true tree184
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificatePair tree185 tree187
  let tree189 : CertifiedTree := certificateChild true tree186
  let tree190 : CertifiedTree := certificateChild true tree183
  let tree191 : CertifiedTree := certificateChild false tree190
  let tree192 : CertifiedTree := certificatePair tree189 tree191
  let tree193 : CertifiedTree := certificatePair tree188 tree192
  let tree194 : CertifiedTree := certificatePair tree182 tree193
  let tree195 : CertifiedTree := certificatePair tree181 tree194
  let tree196 : CertifiedTree := certificatePair tree168 tree195
  let tree197 : CertifiedTree := certificateChild true tree190
  let tree198 : CertifiedTree := certificateChild false tree197
  let tree199 : CertifiedTree := certificateChild true tree197
  let tree200 : CertifiedTree := certificateChild true tree150
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificateChild false tree201
  let tree203 : CertifiedTree := certificateChild false tree202
  let tree204 : CertifiedTree := certificateChild false tree203
  let tree205 : CertifiedTree := certificatePair tree199 tree204
  let tree206 : CertifiedTree := certificatePair tree198 tree205
  let tree207 : CertifiedTree := certificateChild true tree203
  let tree208 : CertifiedTree := certificateChild true tree202
  let tree209 : CertifiedTree := certificateChild false tree208
  let tree210 : CertifiedTree := certificateChild true tree208
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificatePair tree209 tree211
  let tree213 : CertifiedTree := certificatePair tree207 tree212
  let tree214 : CertifiedTree := certificatePair tree206 tree213
  let tree215 : CertifiedTree := certificateChild true tree210
  let tree216 : CertifiedTree := certificateChild true tree201
  let tree217 : CertifiedTree := certificateChild false tree216
  let tree218 : CertifiedTree := certificatePair tree215 tree217
  let tree219 : CertifiedTree := certificateChild true tree216
  let tree220 : CertifiedTree := certificateChild false tree219
  let tree221 : CertifiedTree := certificateChild true tree219
  let tree222 : CertifiedTree := certificateChild false tree221
  let tree223 : CertifiedTree := certificatePair tree220 tree222
  let tree224 : CertifiedTree := certificateChild true tree221
  let tree225 : CertifiedTree := certificateChild true tree200
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificateChild false tree226
  let tree228 : CertifiedTree := certificateChild false tree227
  let tree229 : CertifiedTree := certificatePair tree224 tree228
  let tree230 : CertifiedTree := certificatePair tree223 tree229
  let tree231 : CertifiedTree := certificatePair tree218 tree230
  let tree232 : CertifiedTree := certificatePair tree214 tree231
  let tree233 : CertifiedTree := certificateChild true tree227
  let tree234 : CertifiedTree := certificateChild true tree226
  let tree235 : CertifiedTree := certificateChild false tree234
  let tree236 : CertifiedTree := certificateChild true tree234
  let tree237 : CertifiedTree := certificateChild false tree236
  let tree238 : CertifiedTree := certificatePair tree235 tree237
  let tree239 : CertifiedTree := certificatePair tree233 tree238
  let tree240 : CertifiedTree := certificateChild true tree236
  let tree241 : CertifiedTree := certificateChild true tree225
  let tree242 : CertifiedTree := certificateChild false tree241
  let tree243 : CertifiedTree := certificateChild false tree242
  let tree244 : CertifiedTree := certificatePair tree240 tree243
  let tree245 : CertifiedTree := certificateChild true tree242
  let tree246 : CertifiedTree := certificatePair tree244 tree245
  let tree247 : CertifiedTree := certificatePair tree239 tree246
  let tree248 : CertifiedTree := certificateChild true tree241
  let tree249 : CertifiedTree := ⟨certM5D9p5bW76, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w76⟩
  let tree250 : CertifiedTree := certificateChild false tree249
  let tree251 : CertifiedTree := certificateChild false tree250
  let tree252 : CertifiedTree := certificateChild false tree251
  let tree253 : CertifiedTree := certificateChild false tree252
  let tree254 : CertifiedTree := certificateChild true tree252
  let tree255 : CertifiedTree := certificateChild false tree254
  let tree256 : CertifiedTree := certificatePair tree253 tree255
  let tree257 : CertifiedTree := certificateChild true tree254
  let tree258 : CertifiedTree := certificateChild true tree251
  let tree259 : CertifiedTree := certificateChild false tree258
  let tree260 : CertifiedTree := certificateChild false tree259
  let tree261 : CertifiedTree := certificatePair tree257 tree260
  let tree262 : CertifiedTree := certificatePair tree256 tree261
  let tree263 : CertifiedTree := certificatePair tree248 tree262
  let tree264 : CertifiedTree := certificatePair tree247 tree263
  let tree265 : CertifiedTree := certificatePair tree232 tree264
  let tree266 : CertifiedTree := certificatePair tree196 tree265
  let tree267 : CertifiedTree := certificatePair tree132 tree266
  have htree : certM5D9p5W27 = tree267.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree267.2

end PinwheelDensity.ExactRange.Cover
