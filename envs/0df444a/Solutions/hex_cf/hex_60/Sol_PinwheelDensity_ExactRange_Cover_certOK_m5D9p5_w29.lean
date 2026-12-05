-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w29
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:20.645873+00:00
-- url     : https://prove2.me/submissions/06dffdc0-cd9f-4c00-a992-fc572a7e136f

import Theorems.hex_61.hex_41.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w78
import Theorems.hex_de.hex_13.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w79
import Theorems.hex_a1.hex_92.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w80
import Theorems.hex_f7.hex_2b.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w81
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_58.hex_19.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w29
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
    btOK certM5D9p5W29 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW78, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w78⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild false tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild true tree4
  let tree7 : CertifiedTree := certificateChild true tree2
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificateChild false tree8
  let tree10 : CertifiedTree := certificatePair tree6 tree9
  let tree11 : CertifiedTree := certificatePair tree5 tree10
  let tree12 : CertifiedTree := certificateChild true tree8
  let tree13 : CertifiedTree := certificateChild true tree7
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificatePair tree12 tree14
  let tree16 : CertifiedTree := certificateChild true tree13
  let tree17 : CertifiedTree := ⟨certM5D9p5bW79, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w79⟩
  let tree18 : CertifiedTree := certificateChild false tree17
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificateChild false tree21
  let tree23 : CertifiedTree := certificatePair tree16 tree22
  let tree24 : CertifiedTree := certificatePair tree15 tree23
  let tree25 : CertifiedTree := certificatePair tree11 tree24
  let tree26 : CertifiedTree := certificateChild true tree21
  let tree27 : CertifiedTree := certificateChild true tree20
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificatePair tree26 tree28
  let tree30 : CertifiedTree := certificateChild true tree27
  let tree31 : CertifiedTree := certificateChild true tree19
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificateChild true tree32
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificatePair tree33 tree35
  let tree37 : CertifiedTree := certificatePair tree30 tree36
  let tree38 : CertifiedTree := certificatePair tree29 tree37
  let tree39 : CertifiedTree := certificatePair tree25 tree38
  let tree40 : CertifiedTree := certificateChild true tree34
  let tree41 : CertifiedTree := certificateChild true tree31
  let tree42 : CertifiedTree := certificateChild false tree41
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificatePair tree40 tree43
  let tree45 : CertifiedTree := certificateChild true tree42
  let tree46 : CertifiedTree := certificateChild true tree41
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificatePair tree45 tree47
  let tree49 : CertifiedTree := certificatePair tree44 tree48
  let tree50 : CertifiedTree := certificateChild true tree46
  let tree51 : CertifiedTree := certificateChild true tree18
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificateChild false tree52
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificatePair tree50 tree54
  let tree56 : CertifiedTree := certificateChild true tree53
  let tree57 : CertifiedTree := certificatePair tree55 tree56
  let tree58 : CertifiedTree := certificatePair tree49 tree57
  let tree59 : CertifiedTree := certificateChild true tree52
  let tree60 : CertifiedTree := certificateChild true tree51
  let tree61 : CertifiedTree := certificateChild false tree60
  let tree62 : CertifiedTree := certificatePair tree59 tree61
  let tree63 : CertifiedTree := certificatePair tree58 tree62
  let tree64 : CertifiedTree := certificatePair tree39 tree63
  let tree65 : CertifiedTree := certificateChild true tree60
  let tree66 : CertifiedTree := certificateChild false tree65
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificateChild true tree66
  let tree69 : CertifiedTree := certificateChild true tree65
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificatePair tree68 tree70
  let tree72 : CertifiedTree := certificatePair tree67 tree71
  let tree73 : CertifiedTree := certificateChild true tree69
  let tree74 : CertifiedTree := certificateChild true tree17
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificateChild false tree75
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificatePair tree73 tree78
  let tree80 : CertifiedTree := certificateChild true tree77
  let tree81 : CertifiedTree := certificatePair tree79 tree80
  let tree82 : CertifiedTree := certificatePair tree72 tree81
  let tree83 : CertifiedTree := certificateChild true tree76
  let tree84 : CertifiedTree := certificateChild true tree75
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild true tree85
  let tree88 : CertifiedTree := certificateChild false tree87
  let tree89 : CertifiedTree := certificatePair tree86 tree88
  let tree90 : CertifiedTree := certificateChild true tree87
  let tree91 : CertifiedTree := certificateChild true tree84
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificatePair tree90 tree93
  let tree95 : CertifiedTree := certificatePair tree89 tree94
  let tree96 : CertifiedTree := certificatePair tree83 tree95
  let tree97 : CertifiedTree := certificatePair tree82 tree96
  let tree98 : CertifiedTree := certificateChild true tree92
  let tree99 : CertifiedTree := certificateChild true tree91
  let tree100 : CertifiedTree := certificateChild false tree99
  let tree101 : CertifiedTree := certificatePair tree98 tree100
  let tree102 : CertifiedTree := certificateChild true tree99
  let tree103 : CertifiedTree := certificateChild true tree74
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificatePair tree102 tree106
  let tree108 : CertifiedTree := certificatePair tree101 tree107
  let tree109 : CertifiedTree := certificateChild true tree105
  let tree110 : CertifiedTree := certificateChild true tree104
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificatePair tree109 tree111
  let tree113 : CertifiedTree := certificatePair tree108 tree112
  let tree114 : CertifiedTree := certificateChild true tree110
  let tree115 : CertifiedTree := certificateChild true tree103
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificateChild false tree116
  let tree118 : CertifiedTree := certificatePair tree114 tree117
  let tree119 : CertifiedTree := certificateChild true tree116
  let tree120 : CertifiedTree := certificateChild true tree115
  let tree121 : CertifiedTree := certificateChild false tree120
  let tree122 : CertifiedTree := certificatePair tree119 tree121
  let tree123 : CertifiedTree := certificatePair tree118 tree122
  let tree124 : CertifiedTree := certificatePair tree113 tree123
  let tree125 : CertifiedTree := certificatePair tree97 tree124
  let tree126 : CertifiedTree := certificatePair tree64 tree125
  let tree127 : CertifiedTree := certificateChild true tree120
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificateChild true tree127
  let tree130 : CertifiedTree := ⟨certM5D9p5bW80, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w80⟩
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificateChild false tree132
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificatePair tree129 tree135
  let tree137 : CertifiedTree := certificatePair tree128 tree136
  let tree138 : CertifiedTree := certificateChild true tree134
  let tree139 : CertifiedTree := certificateChild true tree133
  let tree140 : CertifiedTree := certificateChild false tree139
  let tree141 : CertifiedTree := certificatePair tree138 tree140
  let tree142 : CertifiedTree := certificateChild true tree139
  let tree143 : CertifiedTree := certificateChild true tree132
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificatePair tree142 tree145
  let tree147 : CertifiedTree := certificatePair tree141 tree146
  let tree148 : CertifiedTree := certificatePair tree137 tree147
  let tree149 : CertifiedTree := certificateChild true tree144
  let tree150 : CertifiedTree := certificateChild true tree143
  let tree151 : CertifiedTree := certificateChild false tree150
  let tree152 : CertifiedTree := certificatePair tree149 tree151
  let tree153 : CertifiedTree := certificateChild true tree150
  let tree154 : CertifiedTree := certificatePair tree152 tree153
  let tree155 : CertifiedTree := certificateChild true tree131
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificatePair tree154 tree156
  let tree158 : CertifiedTree := certificatePair tree148 tree157
  let tree159 : CertifiedTree := certificateChild true tree155
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificateChild true tree159
  let tree162 : CertifiedTree := certificateChild false tree161
  let tree163 : CertifiedTree := certificateChild true tree161
  let tree164 : CertifiedTree := certificateChild false tree163
  let tree165 : CertifiedTree := certificatePair tree162 tree164
  let tree166 : CertifiedTree := certificatePair tree160 tree165
  let tree167 : CertifiedTree := certificateChild true tree163
  let tree168 : CertifiedTree := certificateChild true tree130
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificateChild false tree170
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificatePair tree167 tree172
  let tree174 : CertifiedTree := certificateChild true tree171
  let tree175 : CertifiedTree := certificateChild true tree170
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificatePair tree174 tree176
  let tree178 : CertifiedTree := certificatePair tree173 tree177
  let tree179 : CertifiedTree := certificatePair tree166 tree178
  let tree180 : CertifiedTree := certificateChild true tree175
  let tree181 : CertifiedTree := certificateChild true tree169
  let tree182 : CertifiedTree := certificateChild false tree181
  let tree183 : CertifiedTree := certificateChild false tree182
  let tree184 : CertifiedTree := certificatePair tree180 tree183
  let tree185 : CertifiedTree := certificateChild true tree182
  let tree186 : CertifiedTree := certificateChild true tree181
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificatePair tree185 tree187
  let tree189 : CertifiedTree := certificatePair tree184 tree188
  let tree190 : CertifiedTree := certificateChild true tree186
  let tree191 : CertifiedTree := certificateChild true tree168
  let tree192 : CertifiedTree := certificateChild false tree191
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificatePair tree190 tree193
  let tree195 : CertifiedTree := certificatePair tree189 tree194
  let tree196 : CertifiedTree := certificatePair tree179 tree195
  let tree197 : CertifiedTree := certificatePair tree158 tree196
  let tree198 : CertifiedTree := certificateChild true tree192
  let tree199 : CertifiedTree := certificateChild true tree191
  let tree200 : CertifiedTree := certificateChild false tree199
  let tree201 : CertifiedTree := certificateChild true tree199
  let tree202 : CertifiedTree := certificateChild false tree201
  let tree203 : CertifiedTree := certificateChild true tree201
  let tree204 : CertifiedTree := certificateChild false tree203
  let tree205 : CertifiedTree := certificatePair tree202 tree204
  let tree206 : CertifiedTree := certificatePair tree200 tree205
  let tree207 : CertifiedTree := certificatePair tree198 tree206
  let tree208 : CertifiedTree := certificateChild true tree203
  let tree209 : CertifiedTree := ⟨certM5D9p5bW81, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w81⟩
  let tree210 : CertifiedTree := certificateChild false tree209
  let tree211 : CertifiedTree := certificateChild false tree210
  let tree212 : CertifiedTree := certificateChild false tree211
  let tree213 : CertifiedTree := certificateChild false tree212
  let tree214 : CertifiedTree := certificateChild false tree213
  let tree215 : CertifiedTree := certificatePair tree208 tree214
  let tree216 : CertifiedTree := certificateChild true tree213
  let tree217 : CertifiedTree := certificatePair tree215 tree216
  let tree218 : CertifiedTree := certificateChild true tree212
  let tree219 : CertifiedTree := certificatePair tree217 tree218
  let tree220 : CertifiedTree := certificatePair tree207 tree219
  let tree221 : CertifiedTree := certificateChild true tree211
  let tree222 : CertifiedTree := certificateChild true tree210
  let tree223 : CertifiedTree := certificateChild false tree222
  let tree224 : CertifiedTree := certificatePair tree221 tree223
  let tree225 : CertifiedTree := certificatePair tree220 tree224
  let tree226 : CertifiedTree := certificatePair tree197 tree225
  let tree227 : CertifiedTree := certificatePair tree126 tree226
  have htree : certM5D9p5W29 = tree227.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree227.2

end PinwheelDensity.ExactRange.Cover
