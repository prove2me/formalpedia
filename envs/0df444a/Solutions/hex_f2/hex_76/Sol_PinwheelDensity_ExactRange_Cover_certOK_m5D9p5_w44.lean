-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w44
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:29.371176+00:00
-- url     : https://prove2.me/submissions/e6bc7e4f-98dc-421f-a5be-51347241307e

import Theorems.hex_94.hex_ed.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w119
import Theorems.hex_86.hex_c3.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w120
import Theorems.hex_2b.hex_7d.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w121
import Theorems.hex_2c.hex_a4.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w122
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_02.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w44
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
    btOK certM5D9p5W44 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW119, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w119⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree5
  let tree7 : CertifiedTree := certificateChild true tree3
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificateChild true tree7
  let tree10 : CertifiedTree := certificateChild false tree9
  let tree11 : CertifiedTree := certificatePair tree8 tree10
  let tree12 : CertifiedTree := certificatePair tree6 tree11
  let tree13 : CertifiedTree := certificateChild true tree9
  let tree14 : CertifiedTree := certificateChild true tree2
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificatePair tree13 tree16
  let tree18 : CertifiedTree := certificateChild true tree15
  let tree19 : CertifiedTree := certificatePair tree17 tree18
  let tree20 : CertifiedTree := certificatePair tree12 tree19
  let tree21 : CertifiedTree := certificateChild true tree14
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificateChild true tree21
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificatePair tree22 tree24
  let tree26 : CertifiedTree := certificateChild true tree23
  let tree27 : CertifiedTree := certificateChild true tree0
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificateChild false tree30
  let tree32 : CertifiedTree := certificatePair tree26 tree31
  let tree33 : CertifiedTree := certificatePair tree25 tree32
  let tree34 : CertifiedTree := certificateChild true tree30
  let tree35 : CertifiedTree := certificateChild true tree29
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificatePair tree34 tree36
  let tree38 : CertifiedTree := certificateChild true tree35
  let tree39 : CertifiedTree := certificatePair tree37 tree38
  let tree40 : CertifiedTree := certificatePair tree33 tree39
  let tree41 : CertifiedTree := certificatePair tree20 tree40
  let tree42 : CertifiedTree := certificateChild true tree28
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild true tree43
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificatePair tree44 tree46
  let tree48 : CertifiedTree := certificateChild true tree45
  let tree49 : CertifiedTree := certificateChild true tree42
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificatePair tree48 tree50
  let tree52 : CertifiedTree := certificatePair tree47 tree51
  let tree53 : CertifiedTree := certificateChild true tree49
  let tree54 : CertifiedTree := certificateChild true tree27
  let tree55 : CertifiedTree := certificateChild false tree54
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificateChild false tree56
  let tree58 : CertifiedTree := certificateChild true tree56
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificatePair tree57 tree59
  let tree61 : CertifiedTree := certificatePair tree53 tree60
  let tree62 : CertifiedTree := certificatePair tree52 tree61
  let tree63 : CertifiedTree := certificateChild true tree58
  let tree64 : CertifiedTree := certificateChild true tree55
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificatePair tree63 tree65
  let tree67 : CertifiedTree := certificateChild true tree64
  let tree68 : CertifiedTree := certificatePair tree66 tree67
  let tree69 : CertifiedTree := certificateChild true tree54
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificateChild true tree70
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificatePair tree71 tree73
  let tree75 : CertifiedTree := certificateChild true tree72
  let tree76 : CertifiedTree := certificateChild true tree69
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificatePair tree75 tree77
  let tree79 : CertifiedTree := certificatePair tree74 tree78
  let tree80 : CertifiedTree := certificatePair tree68 tree79
  let tree81 : CertifiedTree := certificatePair tree62 tree80
  let tree82 : CertifiedTree := certificatePair tree41 tree81
  let tree83 : CertifiedTree := certificateChild true tree76
  let tree84 : CertifiedTree := ⟨certM5D9p5bW120, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w120⟩
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificatePair tree83 tree88
  let tree90 : CertifiedTree := certificateChild true tree87
  let tree91 : CertifiedTree := certificateChild true tree86
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificatePair tree90 tree92
  let tree94 : CertifiedTree := certificatePair tree89 tree93
  let tree95 : CertifiedTree := certificateChild true tree91
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificateChild true tree95
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificatePair tree96 tree98
  let tree100 : CertifiedTree := certificateChild true tree97
  let tree101 : CertifiedTree := certificateChild true tree85
  let tree102 : CertifiedTree := certificateChild false tree101
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificatePair tree100 tree104
  let tree106 : CertifiedTree := certificatePair tree99 tree105
  let tree107 : CertifiedTree := certificateChild true tree103
  let tree108 : CertifiedTree := certificateChild true tree102
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificatePair tree107 tree109
  let tree111 : CertifiedTree := certificateChild true tree108
  let tree112 : CertifiedTree := certificatePair tree110 tree111
  let tree113 : CertifiedTree := certificatePair tree106 tree112
  let tree114 : CertifiedTree := certificatePair tree94 tree113
  let tree115 : CertifiedTree := certificateChild true tree101
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificateChild true tree115
  let tree118 : CertifiedTree := certificateChild false tree117
  let tree119 : CertifiedTree := certificateChild true tree117
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificatePair tree118 tree120
  let tree122 : CertifiedTree := certificatePair tree116 tree121
  let tree123 : CertifiedTree := certificateChild true tree119
  let tree124 : CertifiedTree := certificateChild true tree84
  let tree125 : CertifiedTree := certificateChild false tree124
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificatePair tree123 tree128
  let tree130 : CertifiedTree := certificateChild true tree127
  let tree131 : CertifiedTree := certificateChild true tree126
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificatePair tree130 tree132
  let tree134 : CertifiedTree := certificatePair tree129 tree133
  let tree135 : CertifiedTree := certificatePair tree122 tree134
  let tree136 : CertifiedTree := certificateChild true tree131
  let tree137 : CertifiedTree := certificateChild true tree125
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificateChild false tree138
  let tree140 : CertifiedTree := certificatePair tree136 tree139
  let tree141 : CertifiedTree := certificateChild true tree138
  let tree142 : CertifiedTree := certificateChild true tree137
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificatePair tree141 tree143
  let tree145 : CertifiedTree := certificatePair tree140 tree144
  let tree146 : CertifiedTree := certificateChild true tree142
  let tree147 : CertifiedTree := certificateChild true tree124
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificateChild false tree148
  let tree150 : CertifiedTree := certificatePair tree146 tree149
  let tree151 : CertifiedTree := certificatePair tree145 tree150
  let tree152 : CertifiedTree := certificatePair tree135 tree151
  let tree153 : CertifiedTree := certificatePair tree114 tree152
  let tree154 : CertifiedTree := certificatePair tree82 tree153
  let tree155 : CertifiedTree := certificateChild true tree148
  let tree156 : CertifiedTree := certificateChild true tree147
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificateChild true tree156
  let tree159 : CertifiedTree := certificateChild false tree158
  let tree160 : CertifiedTree := certificateChild true tree158
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificatePair tree159 tree161
  let tree163 : CertifiedTree := certificatePair tree157 tree162
  let tree164 : CertifiedTree := certificatePair tree155 tree163
  let tree165 : CertifiedTree := certificateChild true tree160
  let tree166 : CertifiedTree := ⟨certM5D9p5bW121, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w121⟩
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificateChild false tree170
  let tree172 : CertifiedTree := certificatePair tree165 tree171
  let tree173 : CertifiedTree := certificateChild true tree170
  let tree174 : CertifiedTree := certificateChild true tree169
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificatePair tree173 tree175
  let tree177 : CertifiedTree := certificatePair tree172 tree176
  let tree178 : CertifiedTree := certificateChild true tree174
  let tree179 : CertifiedTree := certificateChild true tree168
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificatePair tree178 tree180
  let tree182 : CertifiedTree := certificatePair tree177 tree181
  let tree183 : CertifiedTree := certificatePair tree164 tree182
  let tree184 : CertifiedTree := certificateChild true tree179
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificateChild true tree184
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificatePair tree185 tree187
  let tree189 : CertifiedTree := certificateChild true tree186
  let tree190 : CertifiedTree := certificateChild true tree167
  let tree191 : CertifiedTree := certificateChild false tree190
  let tree192 : CertifiedTree := certificateChild false tree191
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificatePair tree189 tree193
  let tree195 : CertifiedTree := certificatePair tree188 tree194
  let tree196 : CertifiedTree := certificateChild true tree192
  let tree197 : CertifiedTree := certificateChild true tree191
  let tree198 : CertifiedTree := certificateChild false tree197
  let tree199 : CertifiedTree := certificatePair tree196 tree198
  let tree200 : CertifiedTree := certificateChild true tree197
  let tree201 : CertifiedTree := certificatePair tree199 tree200
  let tree202 : CertifiedTree := certificatePair tree195 tree201
  let tree203 : CertifiedTree := certificateChild true tree190
  let tree204 : CertifiedTree := certificateChild false tree203
  let tree205 : CertifiedTree := certificateChild false tree204
  let tree206 : CertifiedTree := certificateChild true tree204
  let tree207 : CertifiedTree := certificateChild false tree206
  let tree208 : CertifiedTree := certificatePair tree205 tree207
  let tree209 : CertifiedTree := certificateChild true tree206
  let tree210 : CertifiedTree := certificateChild true tree203
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificatePair tree209 tree211
  let tree213 : CertifiedTree := certificatePair tree208 tree212
  let tree214 : CertifiedTree := certificateChild true tree210
  let tree215 : CertifiedTree := certificateChild true tree166
  let tree216 : CertifiedTree := certificateChild false tree215
  let tree217 : CertifiedTree := certificateChild false tree216
  let tree218 : CertifiedTree := certificateChild false tree217
  let tree219 : CertifiedTree := certificatePair tree214 tree218
  let tree220 : CertifiedTree := certificatePair tree213 tree219
  let tree221 : CertifiedTree := certificatePair tree202 tree220
  let tree222 : CertifiedTree := certificatePair tree183 tree221
  let tree223 : CertifiedTree := certificateChild true tree217
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificateChild true tree223
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificatePair tree224 tree226
  let tree228 : CertifiedTree := certificateChild true tree225
  let tree229 : CertifiedTree := certificateChild true tree216
  let tree230 : CertifiedTree := certificateChild false tree229
  let tree231 : CertifiedTree := certificateChild false tree230
  let tree232 : CertifiedTree := certificatePair tree228 tree231
  let tree233 : CertifiedTree := certificatePair tree227 tree232
  let tree234 : CertifiedTree := certificateChild true tree230
  let tree235 : CertifiedTree := certificateChild true tree229
  let tree236 : CertifiedTree := certificateChild false tree235
  let tree237 : CertifiedTree := certificateChild true tree235
  let tree238 : CertifiedTree := certificateChild false tree237
  let tree239 : CertifiedTree := certificatePair tree236 tree238
  let tree240 : CertifiedTree := certificatePair tree234 tree239
  let tree241 : CertifiedTree := certificatePair tree233 tree240
  let tree242 : CertifiedTree := certificateChild true tree237
  let tree243 : CertifiedTree := certificateChild true tree215
  let tree244 : CertifiedTree := certificateChild false tree243
  let tree245 : CertifiedTree := certificateChild false tree244
  let tree246 : CertifiedTree := certificateChild false tree245
  let tree247 : CertifiedTree := certificatePair tree242 tree246
  let tree248 : CertifiedTree := certificateChild true tree245
  let tree249 : CertifiedTree := certificateChild true tree244
  let tree250 : CertifiedTree := certificateChild false tree249
  let tree251 : CertifiedTree := certificatePair tree248 tree250
  let tree252 : CertifiedTree := certificatePair tree247 tree251
  let tree253 : CertifiedTree := certificateChild true tree249
  let tree254 : CertifiedTree := certificateChild true tree243
  let tree255 : CertifiedTree := certificateChild false tree254
  let tree256 : CertifiedTree := certificateChild false tree255
  let tree257 : CertifiedTree := certificateChild true tree255
  let tree258 : CertifiedTree := certificateChild false tree257
  let tree259 : CertifiedTree := certificatePair tree256 tree258
  let tree260 : CertifiedTree := certificatePair tree253 tree259
  let tree261 : CertifiedTree := certificatePair tree252 tree260
  let tree262 : CertifiedTree := certificatePair tree241 tree261
  let tree263 : CertifiedTree := certificateChild true tree257
  let tree264 : CertifiedTree := certificateChild true tree254
  let tree265 : CertifiedTree := certificateChild false tree264
  let tree266 : CertifiedTree := certificatePair tree263 tree265
  let tree267 : CertifiedTree := certificateChild true tree264
  let tree268 : CertifiedTree := certificatePair tree266 tree267
  let tree269 : CertifiedTree := ⟨certM5D9p5bW122, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w122⟩
  let tree270 : CertifiedTree := certificateChild false tree269
  let tree271 : CertifiedTree := certificateChild false tree270
  let tree272 : CertifiedTree := certificateChild false tree271
  let tree273 : CertifiedTree := certificateChild false tree272
  let tree274 : CertifiedTree := certificateChild false tree273
  let tree275 : CertifiedTree := certificateChild true tree273
  let tree276 : CertifiedTree := certificateChild false tree275
  let tree277 : CertifiedTree := certificatePair tree274 tree276
  let tree278 : CertifiedTree := certificateChild true tree275
  let tree279 : CertifiedTree := certificateChild true tree272
  let tree280 : CertifiedTree := certificateChild false tree279
  let tree281 : CertifiedTree := certificateChild false tree280
  let tree282 : CertifiedTree := certificatePair tree278 tree281
  let tree283 : CertifiedTree := certificatePair tree277 tree282
  let tree284 : CertifiedTree := certificatePair tree268 tree283
  let tree285 : CertifiedTree := certificateChild true tree280
  let tree286 : CertifiedTree := certificateChild true tree279
  let tree287 : CertifiedTree := certificateChild false tree286
  let tree288 : CertifiedTree := certificatePair tree285 tree287
  let tree289 : CertifiedTree := certificateChild true tree286
  let tree290 : CertifiedTree := certificateChild true tree271
  let tree291 : CertifiedTree := certificateChild false tree290
  let tree292 : CertifiedTree := certificateChild false tree291
  let tree293 : CertifiedTree := certificateChild false tree292
  let tree294 : CertifiedTree := certificatePair tree289 tree293
  let tree295 : CertifiedTree := certificatePair tree288 tree294
  let tree296 : CertifiedTree := certificateChild true tree292
  let tree297 : CertifiedTree := certificateChild true tree291
  let tree298 : CertifiedTree := certificateChild false tree297
  let tree299 : CertifiedTree := certificatePair tree296 tree298
  let tree300 : CertifiedTree := certificateChild true tree297
  let tree301 : CertifiedTree := certificateChild true tree290
  let tree302 : CertifiedTree := certificateChild false tree301
  let tree303 : CertifiedTree := certificateChild false tree302
  let tree304 : CertifiedTree := certificatePair tree300 tree303
  let tree305 : CertifiedTree := certificatePair tree299 tree304
  let tree306 : CertifiedTree := certificatePair tree295 tree305
  let tree307 : CertifiedTree := certificatePair tree284 tree306
  let tree308 : CertifiedTree := certificatePair tree262 tree307
  let tree309 : CertifiedTree := certificatePair tree222 tree308
  let tree310 : CertifiedTree := certificatePair tree154 tree309
  have htree : certM5D9p5W44 = tree310.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree310.2

end PinwheelDensity.ExactRange.Cover
