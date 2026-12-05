-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w22
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:17.075784+00:00
-- url     : https://prove2.me/submissions/a3818282-f31c-48a3-82dd-6791e23a99a8

import Theorems.hex_c6.hex_da.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w59
import Theorems.hex_3c.hex_69.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w60
import Theorems.hex_94.hex_96.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w61
import Theorems.hex_f1.hex_f0.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w62
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_10.hex_47.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w22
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
    btOK certM5D9p5W22 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW59, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w59⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree3
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificateChild true tree5
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificatePair tree6 tree8
  let tree10 : CertifiedTree := certificateChild true tree7
  let tree11 : CertifiedTree := certificateChild true tree2
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificatePair tree10 tree13
  let tree15 : CertifiedTree := certificatePair tree9 tree14
  let tree16 : CertifiedTree := certificatePair tree4 tree15
  let tree17 : CertifiedTree := certificateChild true tree12
  let tree18 : CertifiedTree := certificateChild true tree11
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificateChild true tree18
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificatePair tree19 tree21
  let tree23 : CertifiedTree := certificatePair tree17 tree22
  let tree24 : CertifiedTree := certificateChild true tree20
  let tree25 : CertifiedTree := ⟨certM5D9p5bW60, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w60⟩
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificatePair tree24 tree29
  let tree31 : CertifiedTree := certificateChild true tree28
  let tree32 : CertifiedTree := certificatePair tree30 tree31
  let tree33 : CertifiedTree := certificatePair tree23 tree32
  let tree34 : CertifiedTree := certificatePair tree16 tree33
  let tree35 : CertifiedTree := certificateChild true tree27
  let tree36 : CertifiedTree := certificateChild true tree26
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificateChild false tree37
  let tree39 : CertifiedTree := certificateChild true tree37
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificatePair tree38 tree40
  let tree42 : CertifiedTree := certificateChild true tree39
  let tree43 : CertifiedTree := certificateChild true tree36
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificatePair tree42 tree44
  let tree46 : CertifiedTree := certificatePair tree41 tree45
  let tree47 : CertifiedTree := certificatePair tree35 tree46
  let tree48 : CertifiedTree := certificateChild true tree43
  let tree49 : CertifiedTree := certificateChild true tree25
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificateChild true tree51
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificatePair tree52 tree54
  let tree56 : CertifiedTree := certificatePair tree48 tree55
  let tree57 : CertifiedTree := certificateChild true tree53
  let tree58 : CertifiedTree := certificateChild true tree50
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificatePair tree57 tree59
  let tree61 : CertifiedTree := certificateChild true tree58
  let tree62 : CertifiedTree := certificatePair tree60 tree61
  let tree63 : CertifiedTree := certificatePair tree56 tree62
  let tree64 : CertifiedTree := certificatePair tree47 tree63
  let tree65 : CertifiedTree := certificatePair tree34 tree64
  let tree66 : CertifiedTree := certificateChild true tree49
  let tree67 : CertifiedTree := ⟨certM5D9p5bW61, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w61⟩
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificateChild true tree70
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificatePair tree71 tree73
  let tree75 : CertifiedTree := certificateChild true tree72
  let tree76 : CertifiedTree := certificateChild true tree69
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificatePair tree75 tree78
  let tree80 : CertifiedTree := certificatePair tree74 tree79
  let tree81 : CertifiedTree := certificateChild true tree77
  let tree82 : CertifiedTree := certificateChild true tree76
  let tree83 : CertifiedTree := certificateChild false tree82
  let tree84 : CertifiedTree := certificatePair tree81 tree83
  let tree85 : CertifiedTree := certificateChild true tree82
  let tree86 : CertifiedTree := certificateChild true tree68
  let tree87 : CertifiedTree := certificateChild false tree86
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificatePair tree85 tree88
  let tree90 : CertifiedTree := certificatePair tree84 tree89
  let tree91 : CertifiedTree := certificatePair tree80 tree90
  let tree92 : CertifiedTree := certificatePair tree66 tree91
  let tree93 : CertifiedTree := certificateChild true tree87
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificateChild true tree93
  let tree96 : CertifiedTree := certificateChild true tree86
  let tree97 : CertifiedTree := certificateChild false tree96
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificatePair tree95 tree98
  let tree100 : CertifiedTree := certificatePair tree94 tree99
  let tree101 : CertifiedTree := certificateChild true tree97
  let tree102 : CertifiedTree := certificateChild true tree96
  let tree103 : CertifiedTree := certificateChild false tree102
  let tree104 : CertifiedTree := certificatePair tree101 tree103
  let tree105 : CertifiedTree := certificateChild true tree102
  let tree106 : CertifiedTree := certificateChild true tree67
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificatePair tree105 tree109
  let tree111 : CertifiedTree := certificatePair tree104 tree110
  let tree112 : CertifiedTree := certificatePair tree100 tree111
  let tree113 : CertifiedTree := certificateChild true tree108
  let tree114 : CertifiedTree := certificateChild true tree107
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificatePair tree113 tree115
  let tree117 : CertifiedTree := certificateChild true tree114
  let tree118 : CertifiedTree := certificateChild true tree106
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificateChild false tree119
  let tree121 : CertifiedTree := certificateChild true tree119
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificatePair tree120 tree122
  let tree124 : CertifiedTree := certificatePair tree117 tree123
  let tree125 : CertifiedTree := certificatePair tree116 tree124
  let tree126 : CertifiedTree := certificatePair tree112 tree125
  let tree127 : CertifiedTree := certificatePair tree92 tree126
  let tree128 : CertifiedTree := certificatePair tree65 tree127
  let tree129 : CertifiedTree := certificateChild true tree121
  let tree130 : CertifiedTree := certificateChild true tree118
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificatePair tree129 tree131
  let tree133 : CertifiedTree := certificateChild true tree130
  let tree134 : CertifiedTree := ⟨certM5D9p5bW62, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w62⟩
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificateChild false tree138
  let tree140 : CertifiedTree := certificatePair tree133 tree139
  let tree141 : CertifiedTree := certificatePair tree132 tree140
  let tree142 : CertifiedTree := certificateChild true tree138
  let tree143 : CertifiedTree := certificateChild true tree137
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificatePair tree142 tree144
  let tree146 : CertifiedTree := certificateChild true tree143
  let tree147 : CertifiedTree := certificateChild true tree136
  let tree148 : CertifiedTree := certificateChild false tree147
  let tree149 : CertifiedTree := certificateChild false tree148
  let tree150 : CertifiedTree := certificatePair tree146 tree149
  let tree151 : CertifiedTree := certificatePair tree145 tree150
  let tree152 : CertifiedTree := certificatePair tree141 tree151
  let tree153 : CertifiedTree := certificateChild true tree148
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificateChild true tree153
  let tree156 : CertifiedTree := certificateChild true tree147
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificateChild false tree157
  let tree159 : CertifiedTree := certificatePair tree155 tree158
  let tree160 : CertifiedTree := certificatePair tree154 tree159
  let tree161 : CertifiedTree := certificateChild true tree157
  let tree162 : CertifiedTree := certificateChild true tree156
  let tree163 : CertifiedTree := certificateChild false tree162
  let tree164 : CertifiedTree := certificatePair tree161 tree163
  let tree165 : CertifiedTree := certificateChild true tree162
  let tree166 : CertifiedTree := certificatePair tree164 tree165
  let tree167 : CertifiedTree := certificatePair tree160 tree166
  let tree168 : CertifiedTree := certificateChild true tree135
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificateChild true tree169
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificateChild true tree171
  let tree174 : CertifiedTree := certificateChild false tree173
  let tree175 : CertifiedTree := certificateChild true tree173
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificatePair tree174 tree176
  let tree178 : CertifiedTree := certificatePair tree172 tree177
  let tree179 : CertifiedTree := certificatePair tree170 tree178
  let tree180 : CertifiedTree := certificatePair tree167 tree179
  let tree181 : CertifiedTree := certificatePair tree152 tree180
  let tree182 : CertifiedTree := certificateChild true tree175
  let tree183 : CertifiedTree := certificateChild true tree168
  let tree184 : CertifiedTree := certificateChild false tree183
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificatePair tree182 tree185
  let tree187 : CertifiedTree := certificateChild true tree184
  let tree188 : CertifiedTree := certificateChild true tree183
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificatePair tree187 tree189
  let tree191 : CertifiedTree := certificatePair tree186 tree190
  let tree192 : CertifiedTree := certificateChild true tree188
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificateChild true tree192
  let tree195 : CertifiedTree := certificateChild false tree194
  let tree196 : CertifiedTree := certificatePair tree193 tree195
  let tree197 : CertifiedTree := certificateChild true tree194
  let tree198 : CertifiedTree := certificateChild true tree134
  let tree199 : CertifiedTree := certificateChild false tree198
  let tree200 : CertifiedTree := certificateChild false tree199
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificateChild false tree201
  let tree203 : CertifiedTree := certificateChild false tree202
  let tree204 : CertifiedTree := certificatePair tree197 tree203
  let tree205 : CertifiedTree := certificatePair tree196 tree204
  let tree206 : CertifiedTree := certificateChild true tree202
  let tree207 : CertifiedTree := certificateChild true tree201
  let tree208 : CertifiedTree := certificateChild false tree207
  let tree209 : CertifiedTree := certificatePair tree206 tree208
  let tree210 : CertifiedTree := certificateChild true tree207
  let tree211 : CertifiedTree := certificateChild true tree200
  let tree212 : CertifiedTree := certificateChild false tree211
  let tree213 : CertifiedTree := certificateChild false tree212
  let tree214 : CertifiedTree := certificatePair tree210 tree213
  let tree215 : CertifiedTree := certificatePair tree209 tree214
  let tree216 : CertifiedTree := certificatePair tree205 tree215
  let tree217 : CertifiedTree := certificatePair tree191 tree216
  let tree218 : CertifiedTree := certificateChild true tree212
  let tree219 : CertifiedTree := certificateChild true tree211
  let tree220 : CertifiedTree := certificateChild false tree219
  let tree221 : CertifiedTree := certificatePair tree218 tree220
  let tree222 : CertifiedTree := certificateChild true tree219
  let tree223 : CertifiedTree := certificateChild true tree199
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificateChild false tree224
  let tree226 : CertifiedTree := certificateChild false tree225
  let tree227 : CertifiedTree := certificatePair tree222 tree226
  let tree228 : CertifiedTree := certificatePair tree221 tree227
  let tree229 : CertifiedTree := certificateChild true tree225
  let tree230 : CertifiedTree := certificateChild true tree224
  let tree231 : CertifiedTree := certificateChild false tree230
  let tree232 : CertifiedTree := certificatePair tree229 tree231
  let tree233 : CertifiedTree := certificateChild true tree230
  let tree234 : CertifiedTree := certificateChild true tree223
  let tree235 : CertifiedTree := certificateChild false tree234
  let tree236 : CertifiedTree := certificateChild false tree235
  let tree237 : CertifiedTree := certificatePair tree233 tree236
  let tree238 : CertifiedTree := certificatePair tree232 tree237
  let tree239 : CertifiedTree := certificatePair tree228 tree238
  let tree240 : CertifiedTree := certificateChild true tree235
  let tree241 : CertifiedTree := certificateChild true tree234
  let tree242 : CertifiedTree := certificateChild false tree241
  let tree243 : CertifiedTree := certificatePair tree240 tree242
  let tree244 : CertifiedTree := certificateChild true tree241
  let tree245 : CertifiedTree := certificatePair tree243 tree244
  let tree246 : CertifiedTree := certificateChild true tree198
  let tree247 : CertifiedTree := certificateChild false tree246
  let tree248 : CertifiedTree := certificateChild false tree247
  let tree249 : CertifiedTree := certificatePair tree245 tree248
  let tree250 : CertifiedTree := certificatePair tree239 tree249
  let tree251 : CertifiedTree := certificatePair tree217 tree250
  let tree252 : CertifiedTree := certificatePair tree181 tree251
  let tree253 : CertifiedTree := certificatePair tree128 tree252
  have htree : certM5D9p5W22 = tree253.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree253.2

end PinwheelDensity.ExactRange.Cover
