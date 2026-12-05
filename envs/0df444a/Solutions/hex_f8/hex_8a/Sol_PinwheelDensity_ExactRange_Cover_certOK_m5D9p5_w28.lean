-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w28
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:27.332662+00:00
-- url     : https://prove2.me/submissions/57884f3a-add4-4afa-a0cd-8057370155bf

import Theorems.hex_67.hex_93.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w76
import Theorems.hex_5d.hex_25.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w77
import Theorems.hex_61.hex_41.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w78
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_13.hex_09.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w28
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
    btOK certM5D9p5W28 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW76, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w76⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree3
  let tree7 : CertifiedTree := certificatePair tree5 tree6
  let tree8 : CertifiedTree := certificateChild true tree1
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild true tree10
  let tree13 : CertifiedTree := certificateChild true tree9
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificatePair tree12 tree14
  let tree16 : CertifiedTree := certificatePair tree11 tree15
  let tree17 : CertifiedTree := certificatePair tree7 tree16
  let tree18 : CertifiedTree := certificateChild true tree13
  let tree19 : CertifiedTree := certificateChild true tree8
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificatePair tree18 tree20
  let tree22 : CertifiedTree := certificateChild true tree19
  let tree23 : CertifiedTree := certificateChild true tree0
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificatePair tree22 tree26
  let tree28 : CertifiedTree := certificatePair tree21 tree27
  let tree29 : CertifiedTree := certificatePair tree17 tree28
  let tree30 : CertifiedTree := certificateChild true tree25
  let tree31 : CertifiedTree := certificateChild false tree30
  let tree32 : CertifiedTree := certificateChild true tree30
  let tree33 : CertifiedTree := certificateChild true tree24
  let tree34 : CertifiedTree := certificateChild false tree33
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificatePair tree32 tree35
  let tree37 : CertifiedTree := certificatePair tree31 tree36
  let tree38 : CertifiedTree := certificateChild true tree34
  let tree39 : CertifiedTree := certificateChild true tree33
  let tree40 : CertifiedTree := certificatePair tree38 tree39
  let tree41 : CertifiedTree := certificatePair tree37 tree40
  let tree42 : CertifiedTree := certificateChild true tree23
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild false tree44
  let tree46 : CertifiedTree := certificateChild true tree44
  let tree47 : CertifiedTree := certificateChild true tree43
  let tree48 : CertifiedTree := certificateChild false tree47
  let tree49 : CertifiedTree := certificatePair tree46 tree48
  let tree50 : CertifiedTree := certificatePair tree45 tree49
  let tree51 : CertifiedTree := certificateChild true tree47
  let tree52 : CertifiedTree := certificateChild true tree42
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificatePair tree51 tree54
  let tree56 : CertifiedTree := certificateChild true tree53
  let tree57 : CertifiedTree := certificateChild true tree52
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificatePair tree56 tree58
  let tree60 : CertifiedTree := certificatePair tree55 tree59
  let tree61 : CertifiedTree := certificatePair tree50 tree60
  let tree62 : CertifiedTree := certificatePair tree41 tree61
  let tree63 : CertifiedTree := certificatePair tree29 tree62
  let tree64 : CertifiedTree := certificateChild true tree57
  let tree65 : CertifiedTree := ⟨certM5D9p5bW77, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w77⟩
  let tree66 : CertifiedTree := certificateChild false tree65
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild true tree69
  let tree72 : CertifiedTree := certificateChild false tree71
  let tree73 : CertifiedTree := certificatePair tree70 tree72
  let tree74 : CertifiedTree := certificatePair tree64 tree73
  let tree75 : CertifiedTree := certificateChild true tree71
  let tree76 : CertifiedTree := certificateChild true tree68
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificateChild true tree76
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificatePair tree77 tree79
  let tree81 : CertifiedTree := certificatePair tree75 tree80
  let tree82 : CertifiedTree := certificatePair tree74 tree81
  let tree83 : CertifiedTree := certificateChild true tree78
  let tree84 : CertifiedTree := certificateChild true tree67
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild true tree85
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificatePair tree86 tree88
  let tree90 : CertifiedTree := certificatePair tree83 tree89
  let tree91 : CertifiedTree := certificateChild true tree87
  let tree92 : CertifiedTree := certificateChild true tree84
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificatePair tree91 tree94
  let tree96 : CertifiedTree := certificateChild true tree93
  let tree97 : CertifiedTree := certificateChild true tree92
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificatePair tree96 tree98
  let tree100 : CertifiedTree := certificatePair tree95 tree99
  let tree101 : CertifiedTree := certificatePair tree90 tree100
  let tree102 : CertifiedTree := certificatePair tree82 tree101
  let tree103 : CertifiedTree := certificateChild true tree97
  let tree104 : CertifiedTree := certificateChild true tree66
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificateChild true tree106
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificatePair tree107 tree109
  let tree111 : CertifiedTree := certificatePair tree103 tree110
  let tree112 : CertifiedTree := certificateChild true tree108
  let tree113 : CertifiedTree := certificateChild true tree105
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificatePair tree112 tree115
  let tree117 : CertifiedTree := certificateChild true tree114
  let tree118 : CertifiedTree := certificateChild true tree113
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificatePair tree117 tree119
  let tree121 : CertifiedTree := certificatePair tree116 tree120
  let tree122 : CertifiedTree := certificatePair tree111 tree121
  let tree123 : CertifiedTree := certificateChild true tree118
  let tree124 : CertifiedTree := certificateChild true tree104
  let tree125 : CertifiedTree := certificateChild false tree124
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild true tree125
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificatePair tree126 tree128
  let tree130 : CertifiedTree := certificatePair tree123 tree129
  let tree131 : CertifiedTree := certificateChild true tree127
  let tree132 : CertifiedTree := certificateChild true tree124
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificatePair tree131 tree134
  let tree136 : CertifiedTree := certificateChild true tree133
  let tree137 : CertifiedTree := certificateChild true tree132
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificatePair tree136 tree138
  let tree140 : CertifiedTree := certificatePair tree135 tree139
  let tree141 : CertifiedTree := certificatePair tree130 tree140
  let tree142 : CertifiedTree := certificatePair tree122 tree141
  let tree143 : CertifiedTree := certificatePair tree102 tree142
  let tree144 : CertifiedTree := certificatePair tree63 tree143
  let tree145 : CertifiedTree := certificateChild true tree137
  let tree146 : CertifiedTree := certificateChild true tree65
  let tree147 : CertifiedTree := certificateChild false tree146
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificateChild false tree148
  let tree150 : CertifiedTree := certificateChild false tree149
  let tree151 : CertifiedTree := certificateChild true tree149
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificatePair tree150 tree152
  let tree154 : CertifiedTree := certificatePair tree145 tree153
  let tree155 : CertifiedTree := certificateChild true tree151
  let tree156 : CertifiedTree := certificateChild true tree148
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificateChild true tree156
  let tree159 : CertifiedTree := certificateChild false tree158
  let tree160 : CertifiedTree := certificatePair tree157 tree159
  let tree161 : CertifiedTree := certificatePair tree155 tree160
  let tree162 : CertifiedTree := certificatePair tree154 tree161
  let tree163 : CertifiedTree := certificateChild true tree158
  let tree164 : CertifiedTree := certificateChild true tree147
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificateChild false tree165
  let tree167 : CertifiedTree := certificateChild true tree165
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificatePair tree166 tree168
  let tree170 : CertifiedTree := certificatePair tree163 tree169
  let tree171 : CertifiedTree := certificateChild true tree167
  let tree172 : CertifiedTree := certificateChild true tree164
  let tree173 : CertifiedTree := certificateChild false tree172
  let tree174 : CertifiedTree := certificateChild false tree173
  let tree175 : CertifiedTree := certificatePair tree171 tree174
  let tree176 : CertifiedTree := certificateChild true tree173
  let tree177 : CertifiedTree := certificateChild true tree172
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificatePair tree176 tree178
  let tree180 : CertifiedTree := certificatePair tree175 tree179
  let tree181 : CertifiedTree := certificatePair tree170 tree180
  let tree182 : CertifiedTree := certificatePair tree162 tree181
  let tree183 : CertifiedTree := certificateChild true tree177
  let tree184 : CertifiedTree := certificateChild true tree146
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificateChild true tree186
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificatePair tree187 tree189
  let tree191 : CertifiedTree := certificatePair tree183 tree190
  let tree192 : CertifiedTree := certificateChild true tree188
  let tree193 : CertifiedTree := certificateChild true tree185
  let tree194 : CertifiedTree := certificateChild false tree193
  let tree195 : CertifiedTree := certificateChild false tree194
  let tree196 : CertifiedTree := certificatePair tree192 tree195
  let tree197 : CertifiedTree := certificateChild true tree194
  let tree198 : CertifiedTree := certificateChild true tree193
  let tree199 : CertifiedTree := certificateChild false tree198
  let tree200 : CertifiedTree := certificatePair tree197 tree199
  let tree201 : CertifiedTree := certificatePair tree196 tree200
  let tree202 : CertifiedTree := certificatePair tree191 tree201
  let tree203 : CertifiedTree := certificateChild true tree198
  let tree204 : CertifiedTree := certificateChild true tree184
  let tree205 : CertifiedTree := certificateChild false tree204
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificateChild true tree205
  let tree208 : CertifiedTree := certificateChild false tree207
  let tree209 : CertifiedTree := certificatePair tree206 tree208
  let tree210 : CertifiedTree := certificatePair tree203 tree209
  let tree211 : CertifiedTree := certificateChild true tree207
  let tree212 : CertifiedTree := certificateChild true tree204
  let tree213 : CertifiedTree := certificateChild false tree212
  let tree214 : CertifiedTree := certificateChild false tree213
  let tree215 : CertifiedTree := certificatePair tree211 tree214
  let tree216 : CertifiedTree := certificateChild true tree213
  let tree217 : CertifiedTree := certificateChild true tree212
  let tree218 : CertifiedTree := certificateChild false tree217
  let tree219 : CertifiedTree := certificatePair tree216 tree218
  let tree220 : CertifiedTree := certificatePair tree215 tree219
  let tree221 : CertifiedTree := certificatePair tree210 tree220
  let tree222 : CertifiedTree := certificatePair tree202 tree221
  let tree223 : CertifiedTree := certificatePair tree182 tree222
  let tree224 : CertifiedTree := certificateChild true tree217
  let tree225 : CertifiedTree := ⟨certM5D9p5bW78, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w78⟩
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificateChild false tree226
  let tree228 : CertifiedTree := certificateChild false tree227
  let tree229 : CertifiedTree := certificateChild false tree228
  let tree230 : CertifiedTree := certificatePair tree224 tree229
  let tree231 : CertifiedTree := certificateChild true tree228
  let tree232 : CertifiedTree := certificateChild false tree231
  let tree233 : CertifiedTree := certificateChild true tree231
  let tree234 : CertifiedTree := certificateChild true tree227
  let tree235 : CertifiedTree := certificateChild false tree234
  let tree236 : CertifiedTree := certificateChild false tree235
  let tree237 : CertifiedTree := certificatePair tree233 tree236
  let tree238 : CertifiedTree := certificatePair tree232 tree237
  let tree239 : CertifiedTree := certificatePair tree230 tree238
  let tree240 : CertifiedTree := certificateChild true tree235
  let tree241 : CertifiedTree := certificateChild true tree234
  let tree242 : CertifiedTree := certificatePair tree240 tree241
  let tree243 : CertifiedTree := certificateChild true tree226
  let tree244 : CertifiedTree := certificateChild false tree243
  let tree245 : CertifiedTree := certificatePair tree242 tree244
  let tree246 : CertifiedTree := certificatePair tree239 tree245
  let tree247 : CertifiedTree := certificateChild true tree243
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificateChild false tree248
  let tree250 : CertifiedTree := certificateChild true tree248
  let tree251 : CertifiedTree := certificateChild true tree247
  let tree252 : CertifiedTree := certificateChild false tree251
  let tree253 : CertifiedTree := certificatePair tree250 tree252
  let tree254 : CertifiedTree := certificatePair tree249 tree253
  let tree255 : CertifiedTree := certificateChild true tree251
  let tree256 : CertifiedTree := certificateChild true tree225
  let tree257 : CertifiedTree := certificateChild false tree256
  let tree258 : CertifiedTree := certificateChild false tree257
  let tree259 : CertifiedTree := certificateChild false tree258
  let tree260 : CertifiedTree := certificateChild false tree259
  let tree261 : CertifiedTree := certificatePair tree255 tree260
  let tree262 : CertifiedTree := certificateChild true tree259
  let tree263 : CertifiedTree := certificateChild true tree258
  let tree264 : CertifiedTree := certificateChild false tree263
  let tree265 : CertifiedTree := certificatePair tree262 tree264
  let tree266 : CertifiedTree := certificatePair tree261 tree265
  let tree267 : CertifiedTree := certificatePair tree254 tree266
  let tree268 : CertifiedTree := certificateChild true tree263
  let tree269 : CertifiedTree := certificateChild true tree257
  let tree270 : CertifiedTree := certificateChild false tree269
  let tree271 : CertifiedTree := certificatePair tree268 tree270
  let tree272 : CertifiedTree := certificateChild true tree269
  let tree273 : CertifiedTree := certificateChild true tree256
  let tree274 : CertifiedTree := certificateChild false tree273
  let tree275 : CertifiedTree := certificateChild false tree274
  let tree276 : CertifiedTree := certificatePair tree272 tree275
  let tree277 : CertifiedTree := certificatePair tree271 tree276
  let tree278 : CertifiedTree := certificatePair tree267 tree277
  let tree279 : CertifiedTree := certificatePair tree246 tree278
  let tree280 : CertifiedTree := certificatePair tree223 tree279
  let tree281 : CertifiedTree := certificatePair tree144 tree280
  have htree : certM5D9p5W28 = tree281.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree281.2

end PinwheelDensity.ExactRange.Cover
