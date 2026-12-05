-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w6
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:49.451378+00:00
-- url     : https://prove2.me/submissions/5587d92f-d64c-4e0e-b8c9-7abccdb6cfa5

import Theorems.hex_95.hex_fe.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w16
import Theorems.hex_28.hex_29.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w17
import Theorems.hex_d9.hex_b3.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w18
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_72.hex_25.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w6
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
    btOK certM5D9p5W6 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW16, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w16⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificateChild true tree5
  let tree8 : CertifiedTree := certificateChild true tree3
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificatePair tree7 tree9
  let tree11 : CertifiedTree := certificatePair tree6 tree10
  let tree12 : CertifiedTree := certificateChild true tree8
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificateChild true tree12
  let tree15 : CertifiedTree := certificateChild true tree2
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificatePair tree14 tree17
  let tree19 : CertifiedTree := certificatePair tree13 tree18
  let tree20 : CertifiedTree := certificatePair tree11 tree19
  let tree21 : CertifiedTree := certificateChild true tree16
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificateChild true tree21
  let tree24 : CertifiedTree := certificateChild true tree15
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificatePair tree23 tree26
  let tree28 : CertifiedTree := certificatePair tree22 tree27
  let tree29 : CertifiedTree := certificateChild true tree25
  let tree30 : CertifiedTree := certificateChild true tree24
  let tree31 : CertifiedTree := certificateChild false tree30
  let tree32 : CertifiedTree := certificatePair tree29 tree31
  let tree33 : CertifiedTree := certificateChild true tree30
  let tree34 : CertifiedTree := certificateChild true tree0
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificatePair tree33 tree38
  let tree40 : CertifiedTree := certificatePair tree32 tree39
  let tree41 : CertifiedTree := certificatePair tree28 tree40
  let tree42 : CertifiedTree := certificatePair tree20 tree41
  let tree43 : CertifiedTree := certificateChild true tree37
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild true tree43
  let tree46 : CertifiedTree := certificateChild true tree36
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificatePair tree45 tree47
  let tree49 : CertifiedTree := certificatePair tree44 tree48
  let tree50 : CertifiedTree := certificateChild true tree46
  let tree51 : CertifiedTree := certificateChild true tree35
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild true tree52
  let tree55 : CertifiedTree := certificateChild false tree54
  let tree56 : CertifiedTree := certificatePair tree53 tree55
  let tree57 : CertifiedTree := certificatePair tree50 tree56
  let tree58 : CertifiedTree := certificatePair tree49 tree57
  let tree59 : CertifiedTree := certificateChild true tree54
  let tree60 : CertifiedTree := certificateChild true tree51
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificatePair tree59 tree61
  let tree63 : CertifiedTree := certificateChild true tree60
  let tree64 : CertifiedTree := certificateChild true tree34
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificateChild false tree65
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificateChild true tree66
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificatePair tree67 tree69
  let tree71 : CertifiedTree := certificatePair tree63 tree70
  let tree72 : CertifiedTree := certificatePair tree62 tree71
  let tree73 : CertifiedTree := certificatePair tree58 tree72
  let tree74 : CertifiedTree := certificatePair tree42 tree73
  let tree75 : CertifiedTree := certificateChild true tree68
  let tree76 : CertifiedTree := certificateChild true tree65
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificateChild true tree76
  let tree79 : CertifiedTree := certificateChild false tree78
  let tree80 : CertifiedTree := certificatePair tree77 tree79
  let tree81 : CertifiedTree := certificatePair tree75 tree80
  let tree82 : CertifiedTree := certificateChild true tree78
  let tree83 : CertifiedTree := certificateChild true tree64
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificateChild true tree84
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificatePair tree85 tree87
  let tree89 : CertifiedTree := certificatePair tree82 tree88
  let tree90 : CertifiedTree := certificatePair tree81 tree89
  let tree91 : CertifiedTree := certificateChild true tree86
  let tree92 : CertifiedTree := certificateChild true tree83
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificatePair tree91 tree93
  let tree95 : CertifiedTree := certificateChild true tree92
  let tree96 : CertifiedTree := ⟨certM5D9p5bW17, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w17⟩
  let tree97 : CertifiedTree := certificateChild false tree96
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificateChild false tree99
  let tree101 : CertifiedTree := certificatePair tree95 tree100
  let tree102 : CertifiedTree := certificatePair tree94 tree101
  let tree103 : CertifiedTree := certificatePair tree90 tree102
  let tree104 : CertifiedTree := certificateChild true tree99
  let tree105 : CertifiedTree := certificateChild true tree98
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild true tree105
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificateChild true tree107
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificatePair tree108 tree110
  let tree112 : CertifiedTree := certificatePair tree106 tree111
  let tree113 : CertifiedTree := certificatePair tree104 tree112
  let tree114 : CertifiedTree := certificateChild true tree109
  let tree115 : CertifiedTree := certificateChild true tree97
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificatePair tree114 tree117
  let tree119 : CertifiedTree := certificateChild true tree116
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificateChild true tree119
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificatePair tree120 tree122
  let tree124 : CertifiedTree := certificateChild true tree121
  let tree125 : CertifiedTree := certificateChild true tree115
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificatePair tree124 tree127
  let tree129 : CertifiedTree := certificatePair tree123 tree128
  let tree130 : CertifiedTree := certificatePair tree118 tree129
  let tree131 : CertifiedTree := certificatePair tree113 tree130
  let tree132 : CertifiedTree := certificatePair tree103 tree131
  let tree133 : CertifiedTree := certificatePair tree74 tree132
  let tree134 : CertifiedTree := certificateChild true tree126
  let tree135 : CertifiedTree := certificateChild true tree125
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild true tree135
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificatePair tree136 tree138
  let tree140 : CertifiedTree := certificatePair tree134 tree139
  let tree141 : CertifiedTree := certificateChild true tree137
  let tree142 : CertifiedTree := certificateChild true tree96
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificatePair tree141 tree145
  let tree147 : CertifiedTree := certificatePair tree140 tree146
  let tree148 : CertifiedTree := certificateChild true tree144
  let tree149 : CertifiedTree := certificateChild true tree143
  let tree150 : CertifiedTree := certificateChild false tree149
  let tree151 : CertifiedTree := certificateChild true tree149
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild true tree151
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificatePair tree152 tree154
  let tree156 : CertifiedTree := certificatePair tree150 tree155
  let tree157 : CertifiedTree := certificatePair tree148 tree156
  let tree158 : CertifiedTree := certificatePair tree147 tree157
  let tree159 : CertifiedTree := certificateChild true tree153
  let tree160 : CertifiedTree := certificateChild true tree142
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificateChild false tree161
  let tree163 : CertifiedTree := certificatePair tree159 tree162
  let tree164 : CertifiedTree := certificateChild true tree161
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificateChild true tree164
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificatePair tree165 tree167
  let tree169 : CertifiedTree := certificateChild true tree166
  let tree170 : CertifiedTree := certificateChild true tree160
  let tree171 : CertifiedTree := certificateChild false tree170
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificatePair tree169 tree172
  let tree174 : CertifiedTree := certificatePair tree168 tree173
  let tree175 : CertifiedTree := certificatePair tree163 tree174
  let tree176 : CertifiedTree := certificateChild true tree171
  let tree177 : CertifiedTree := certificateChild true tree170
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificateChild true tree177
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificatePair tree178 tree180
  let tree182 : CertifiedTree := certificatePair tree176 tree181
  let tree183 : CertifiedTree := certificateChild true tree179
  let tree184 : CertifiedTree := ⟨certM5D9p5bW18, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w18⟩
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificateChild false tree185
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificateChild false tree187
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificatePair tree183 tree189
  let tree191 : CertifiedTree := certificateChild true tree188
  let tree192 : CertifiedTree := certificateChild true tree187
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificatePair tree191 tree193
  let tree195 : CertifiedTree := certificatePair tree190 tree194
  let tree196 : CertifiedTree := certificatePair tree182 tree195
  let tree197 : CertifiedTree := certificatePair tree175 tree196
  let tree198 : CertifiedTree := certificatePair tree158 tree197
  let tree199 : CertifiedTree := certificateChild true tree192
  let tree200 : CertifiedTree := certificateChild true tree186
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificatePair tree199 tree201
  let tree203 : CertifiedTree := certificateChild true tree200
  let tree204 : CertifiedTree := certificateChild true tree185
  let tree205 : CertifiedTree := certificateChild false tree204
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificatePair tree203 tree206
  let tree208 : CertifiedTree := certificatePair tree202 tree207
  let tree209 : CertifiedTree := certificateChild true tree205
  let tree210 : CertifiedTree := certificateChild false tree209
  let tree211 : CertifiedTree := certificateChild true tree209
  let tree212 : CertifiedTree := certificateChild true tree204
  let tree213 : CertifiedTree := certificateChild false tree212
  let tree214 : CertifiedTree := certificateChild false tree213
  let tree215 : CertifiedTree := certificatePair tree211 tree214
  let tree216 : CertifiedTree := certificatePair tree210 tree215
  let tree217 : CertifiedTree := certificateChild true tree213
  let tree218 : CertifiedTree := certificateChild true tree212
  let tree219 : CertifiedTree := certificateChild false tree218
  let tree220 : CertifiedTree := certificatePair tree217 tree219
  let tree221 : CertifiedTree := certificateChild true tree218
  let tree222 : CertifiedTree := certificateChild true tree184
  let tree223 : CertifiedTree := certificateChild false tree222
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificatePair tree221 tree226
  let tree228 : CertifiedTree := certificatePair tree220 tree227
  let tree229 : CertifiedTree := certificatePair tree216 tree228
  let tree230 : CertifiedTree := certificatePair tree208 tree229
  let tree231 : CertifiedTree := certificateChild true tree225
  let tree232 : CertifiedTree := certificateChild true tree224
  let tree233 : CertifiedTree := certificatePair tree231 tree232
  let tree234 : CertifiedTree := certificateChild true tree223
  let tree235 : CertifiedTree := certificatePair tree233 tree234
  let tree236 : CertifiedTree := certificateChild true tree222
  let tree237 : CertifiedTree := certificateChild false tree236
  let tree238 : CertifiedTree := certificateChild false tree237
  let tree239 : CertifiedTree := certificateChild false tree238
  let tree240 : CertifiedTree := certificateChild true tree238
  let tree241 : CertifiedTree := certificateChild true tree237
  let tree242 : CertifiedTree := certificateChild false tree241
  let tree243 : CertifiedTree := certificatePair tree240 tree242
  let tree244 : CertifiedTree := certificatePair tree239 tree243
  let tree245 : CertifiedTree := certificateChild true tree241
  let tree246 : CertifiedTree := certificateChild true tree236
  let tree247 : CertifiedTree := certificateChild false tree246
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificatePair tree245 tree248
  let tree250 : CertifiedTree := certificateChild true tree247
  let tree251 : CertifiedTree := certificateChild true tree246
  let tree252 : CertifiedTree := certificateChild false tree251
  let tree253 : CertifiedTree := certificatePair tree250 tree252
  let tree254 : CertifiedTree := certificatePair tree249 tree253
  let tree255 : CertifiedTree := certificatePair tree244 tree254
  let tree256 : CertifiedTree := certificatePair tree235 tree255
  let tree257 : CertifiedTree := certificatePair tree230 tree256
  let tree258 : CertifiedTree := certificatePair tree198 tree257
  let tree259 : CertifiedTree := certificatePair tree133 tree258
  have htree : certM5D9p5W6 = tree259.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree259.2

end PinwheelDensity.ExactRange.Cover
