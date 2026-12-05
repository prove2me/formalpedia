-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w30
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:49.485063+00:00
-- url     : https://prove2.me/submissions/fe1fe563-3442-4c98-a351-5a48f745961c

import Theorems.hex_f7.hex_2b.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w81
import Theorems.hex_cb.hex_47.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w82
import Theorems.hex_c8.hex_ba.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w83
import Theorems.hex_47.hex_64.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w84
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_44.hex_3d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w30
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
    btOK certM5D9p5W30 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW81, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w81⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild false tree5
  let tree7 : CertifiedTree := certificateChild true tree5
  let tree8 : CertifiedTree := certificateChild true tree4
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificatePair tree7 tree9
  let tree11 : CertifiedTree := certificatePair tree6 tree10
  let tree12 : CertifiedTree := certificateChild true tree8
  let tree13 : CertifiedTree := certificateChild true tree3
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificatePair tree12 tree15
  let tree17 : CertifiedTree := certificateChild true tree14
  let tree18 : CertifiedTree := certificateChild true tree13
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificatePair tree17 tree19
  let tree21 : CertifiedTree := certificatePair tree16 tree20
  let tree22 : CertifiedTree := certificatePair tree11 tree21
  let tree23 : CertifiedTree := certificateChild true tree18
  let tree24 : CertifiedTree := certificateChild true tree0
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificatePair tree23 tree28
  let tree30 : CertifiedTree := certificateChild true tree27
  let tree31 : CertifiedTree := certificatePair tree29 tree30
  let tree32 : CertifiedTree := certificateChild true tree26
  let tree33 : CertifiedTree := certificatePair tree31 tree32
  let tree34 : CertifiedTree := certificatePair tree22 tree33
  let tree35 : CertifiedTree := certificateChild true tree25
  let tree36 : CertifiedTree := certificateChild true tree24
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificatePair tree35 tree37
  let tree39 : CertifiedTree := certificatePair tree34 tree38
  let tree40 : CertifiedTree := certificateChild true tree36
  let tree41 : CertifiedTree := ⟨certM5D9p5bW82, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w82⟩
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificatePair tree40 tree43
  let tree45 : CertifiedTree := certificateChild true tree42
  let tree46 : CertifiedTree := certificateChild false tree45
  let tree47 : CertifiedTree := certificateChild true tree45
  let tree48 : CertifiedTree := certificateChild false tree47
  let tree49 : CertifiedTree := certificateChild true tree47
  let tree50 : CertifiedTree := certificateChild false tree49
  let tree51 : CertifiedTree := certificateChild true tree49
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificatePair tree50 tree52
  let tree54 : CertifiedTree := certificatePair tree48 tree53
  let tree55 : CertifiedTree := certificatePair tree46 tree54
  let tree56 : CertifiedTree := certificateChild true tree51
  let tree57 : CertifiedTree := certificateChild true tree41
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificatePair tree56 tree61
  let tree63 : CertifiedTree := certificateChild true tree60
  let tree64 : CertifiedTree := certificateChild true tree59
  let tree65 : CertifiedTree := certificateChild false tree64
  let tree66 : CertifiedTree := certificatePair tree63 tree65
  let tree67 : CertifiedTree := certificatePair tree62 tree66
  let tree68 : CertifiedTree := certificateChild true tree64
  let tree69 : CertifiedTree := certificateChild true tree58
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificatePair tree68 tree71
  let tree73 : CertifiedTree := certificateChild true tree70
  let tree74 : CertifiedTree := certificateChild true tree69
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificatePair tree73 tree75
  let tree77 : CertifiedTree := certificatePair tree72 tree76
  let tree78 : CertifiedTree := certificatePair tree67 tree77
  let tree79 : CertifiedTree := certificatePair tree55 tree78
  let tree80 : CertifiedTree := certificatePair tree44 tree79
  let tree81 : CertifiedTree := certificatePair tree39 tree80
  let tree82 : CertifiedTree := certificateChild true tree74
  let tree83 : CertifiedTree := certificateChild true tree57
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificatePair tree82 tree86
  let tree88 : CertifiedTree := certificateChild true tree85
  let tree89 : CertifiedTree := certificateChild true tree84
  let tree90 : CertifiedTree := certificateChild false tree89
  let tree91 : CertifiedTree := certificatePair tree88 tree90
  let tree92 : CertifiedTree := certificatePair tree87 tree91
  let tree93 : CertifiedTree := certificateChild true tree89
  let tree94 : CertifiedTree := certificateChild true tree83
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificateChild false tree95
  let tree97 : CertifiedTree := certificatePair tree93 tree96
  let tree98 : CertifiedTree := certificateChild true tree95
  let tree99 : CertifiedTree := certificateChild true tree94
  let tree100 : CertifiedTree := certificateChild false tree99
  let tree101 : CertifiedTree := certificatePair tree98 tree100
  let tree102 : CertifiedTree := certificatePair tree97 tree101
  let tree103 : CertifiedTree := certificatePair tree92 tree102
  let tree104 : CertifiedTree := certificateChild true tree99
  let tree105 : CertifiedTree := ⟨certM5D9p5bW83, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w83⟩
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild false tree106
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificateChild true tree109
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificatePair tree110 tree112
  let tree114 : CertifiedTree := certificatePair tree104 tree113
  let tree115 : CertifiedTree := certificateChild true tree111
  let tree116 : CertifiedTree := certificateChild true tree108
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificatePair tree115 tree117
  let tree119 : CertifiedTree := certificateChild true tree116
  let tree120 : CertifiedTree := certificatePair tree118 tree119
  let tree121 : CertifiedTree := certificatePair tree114 tree120
  let tree122 : CertifiedTree := certificatePair tree103 tree121
  let tree123 : CertifiedTree := certificateChild true tree107
  let tree124 : CertifiedTree := certificateChild false tree123
  let tree125 : CertifiedTree := certificateChild false tree124
  let tree126 : CertifiedTree := certificateChild true tree124
  let tree127 : CertifiedTree := certificateChild false tree126
  let tree128 : CertifiedTree := certificatePair tree125 tree127
  let tree129 : CertifiedTree := certificateChild true tree126
  let tree130 : CertifiedTree := certificateChild true tree123
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificatePair tree129 tree131
  let tree133 : CertifiedTree := certificatePair tree128 tree132
  let tree134 : CertifiedTree := certificateChild true tree130
  let tree135 : CertifiedTree := certificateChild true tree106
  let tree136 : CertifiedTree := certificateChild false tree135
  let tree137 : CertifiedTree := certificateChild false tree136
  let tree138 : CertifiedTree := certificateChild false tree137
  let tree139 : CertifiedTree := certificateChild true tree137
  let tree140 : CertifiedTree := certificateChild false tree139
  let tree141 : CertifiedTree := certificatePair tree138 tree140
  let tree142 : CertifiedTree := certificatePair tree134 tree141
  let tree143 : CertifiedTree := certificatePair tree133 tree142
  let tree144 : CertifiedTree := certificateChild true tree139
  let tree145 : CertifiedTree := certificateChild true tree136
  let tree146 : CertifiedTree := certificateChild false tree145
  let tree147 : CertifiedTree := certificatePair tree144 tree146
  let tree148 : CertifiedTree := certificateChild true tree145
  let tree149 : CertifiedTree := certificatePair tree147 tree148
  let tree150 : CertifiedTree := certificateChild true tree135
  let tree151 : CertifiedTree := certificateChild false tree150
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild true tree151
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificatePair tree152 tree154
  let tree156 : CertifiedTree := certificateChild true tree153
  let tree157 : CertifiedTree := certificateChild true tree150
  let tree158 : CertifiedTree := certificateChild false tree157
  let tree159 : CertifiedTree := certificatePair tree156 tree158
  let tree160 : CertifiedTree := certificatePair tree155 tree159
  let tree161 : CertifiedTree := certificatePair tree149 tree160
  let tree162 : CertifiedTree := certificatePair tree143 tree161
  let tree163 : CertifiedTree := certificatePair tree122 tree162
  let tree164 : CertifiedTree := certificateChild true tree157
  let tree165 : CertifiedTree := certificateChild true tree105
  let tree166 : CertifiedTree := certificateChild false tree165
  let tree167 : CertifiedTree := certificateChild false tree166
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificateChild true tree168
  let tree171 : CertifiedTree := certificateChild false tree170
  let tree172 : CertifiedTree := certificatePair tree169 tree171
  let tree173 : CertifiedTree := certificatePair tree164 tree172
  let tree174 : CertifiedTree := certificateChild true tree170
  let tree175 : CertifiedTree := certificateChild true tree167
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificatePair tree174 tree176
  let tree178 : CertifiedTree := certificateChild true tree175
  let tree179 : CertifiedTree := certificatePair tree177 tree178
  let tree180 : CertifiedTree := certificatePair tree173 tree179
  let tree181 : CertifiedTree := certificateChild true tree166
  let tree182 : CertifiedTree := certificateChild false tree181
  let tree183 : CertifiedTree := certificateChild false tree182
  let tree184 : CertifiedTree := certificateChild true tree182
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificatePair tree183 tree185
  let tree187 : CertifiedTree := certificateChild true tree184
  let tree188 : CertifiedTree := certificateChild true tree181
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificatePair tree187 tree189
  let tree191 : CertifiedTree := certificatePair tree186 tree190
  let tree192 : CertifiedTree := certificateChild true tree188
  let tree193 : CertifiedTree := certificateChild true tree165
  let tree194 : CertifiedTree := certificateChild false tree193
  let tree195 : CertifiedTree := certificateChild false tree194
  let tree196 : CertifiedTree := certificateChild false tree195
  let tree197 : CertifiedTree := certificateChild true tree195
  let tree198 : CertifiedTree := certificateChild false tree197
  let tree199 : CertifiedTree := certificatePair tree196 tree198
  let tree200 : CertifiedTree := certificatePair tree192 tree199
  let tree201 : CertifiedTree := certificatePair tree191 tree200
  let tree202 : CertifiedTree := certificatePair tree180 tree201
  let tree203 : CertifiedTree := certificateChild true tree197
  let tree204 : CertifiedTree := certificateChild true tree194
  let tree205 : CertifiedTree := certificateChild false tree204
  let tree206 : CertifiedTree := certificatePair tree203 tree205
  let tree207 : CertifiedTree := certificateChild true tree204
  let tree208 : CertifiedTree := certificatePair tree206 tree207
  let tree209 : CertifiedTree := certificateChild true tree193
  let tree210 : CertifiedTree := certificateChild false tree209
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificateChild true tree210
  let tree213 : CertifiedTree := certificateChild false tree212
  let tree214 : CertifiedTree := certificatePair tree211 tree213
  let tree215 : CertifiedTree := certificateChild true tree212
  let tree216 : CertifiedTree := certificateChild true tree209
  let tree217 : CertifiedTree := certificateChild false tree216
  let tree218 : CertifiedTree := certificateChild false tree217
  let tree219 : CertifiedTree := certificatePair tree215 tree218
  let tree220 : CertifiedTree := certificatePair tree214 tree219
  let tree221 : CertifiedTree := certificatePair tree208 tree220
  let tree222 : CertifiedTree := certificateChild true tree217
  let tree223 : CertifiedTree := certificateChild true tree216
  let tree224 : CertifiedTree := certificateChild false tree223
  let tree225 : CertifiedTree := certificatePair tree222 tree224
  let tree226 : CertifiedTree := certificateChild true tree223
  let tree227 : CertifiedTree := ⟨certM5D9p5bW84, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w84⟩
  let tree228 : CertifiedTree := certificateChild false tree227
  let tree229 : CertifiedTree := certificateChild false tree228
  let tree230 : CertifiedTree := certificateChild false tree229
  let tree231 : CertifiedTree := certificateChild false tree230
  let tree232 : CertifiedTree := certificateChild false tree231
  let tree233 : CertifiedTree := certificatePair tree226 tree232
  let tree234 : CertifiedTree := certificatePair tree225 tree233
  let tree235 : CertifiedTree := certificateChild true tree231
  let tree236 : CertifiedTree := certificateChild true tree230
  let tree237 : CertifiedTree := certificateChild false tree236
  let tree238 : CertifiedTree := certificatePair tree235 tree237
  let tree239 : CertifiedTree := certificateChild true tree236
  let tree240 : CertifiedTree := certificateChild true tree229
  let tree241 : CertifiedTree := certificateChild false tree240
  let tree242 : CertifiedTree := certificateChild false tree241
  let tree243 : CertifiedTree := certificatePair tree239 tree242
  let tree244 : CertifiedTree := certificatePair tree238 tree243
  let tree245 : CertifiedTree := certificatePair tree234 tree244
  let tree246 : CertifiedTree := certificatePair tree221 tree245
  let tree247 : CertifiedTree := certificatePair tree202 tree246
  let tree248 : CertifiedTree := certificatePair tree163 tree247
  let tree249 : CertifiedTree := certificatePair tree81 tree248
  have htree : certM5D9p5W30 = tree249.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree249.2

end PinwheelDensity.ExactRange.Cover
