-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w55
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:35:46.574047+00:00
-- url     : https://prove2.me/submissions/1f1d9f56-a4d9-4225-87b1-03c01a818605

import Theorems.hex_58.hex_74.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w149
import Theorems.hex_58.hex_f5.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w150
import Theorems.hex_8f.hex_15.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w151
import Theorems.hex_f0.hex_1d.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w152
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_57.hex_61.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w55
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
    btOK certM5D9p5W55 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW149, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w149⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild true tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild false tree4
  let tree6 : CertifiedTree := certificateChild true tree4
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificatePair tree5 tree7
  let tree9 : CertifiedTree := certificateChild true tree6
  let tree10 : CertifiedTree := certificateChild true tree0
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificateChild false tree12
  let tree14 : CertifiedTree := certificatePair tree9 tree13
  let tree15 : CertifiedTree := certificatePair tree8 tree14
  let tree16 : CertifiedTree := certificateChild true tree12
  let tree17 : CertifiedTree := certificateChild false tree16
  let tree18 : CertifiedTree := certificateChild true tree16
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificatePair tree17 tree19
  let tree21 : CertifiedTree := certificateChild true tree18
  let tree22 : CertifiedTree := certificateChild true tree11
  let tree23 : CertifiedTree := certificateChild false tree22
  let tree24 : CertifiedTree := certificateChild false tree23
  let tree25 : CertifiedTree := certificateChild true tree23
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificatePair tree24 tree26
  let tree28 : CertifiedTree := certificatePair tree21 tree27
  let tree29 : CertifiedTree := certificatePair tree20 tree28
  let tree30 : CertifiedTree := certificatePair tree15 tree29
  let tree31 : CertifiedTree := certificateChild true tree25
  let tree32 : CertifiedTree := certificateChild true tree22
  let tree33 : CertifiedTree := certificateChild false tree32
  let tree34 : CertifiedTree := certificatePair tree31 tree33
  let tree35 : CertifiedTree := certificateChild true tree32
  let tree36 : CertifiedTree := certificateChild false tree35
  let tree37 : CertifiedTree := certificateChild true tree35
  let tree38 : CertifiedTree := certificateChild true tree10
  let tree39 : CertifiedTree := certificateChild false tree38
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificateChild false tree40
  let tree42 : CertifiedTree := certificatePair tree37 tree41
  let tree43 : CertifiedTree := certificatePair tree36 tree42
  let tree44 : CertifiedTree := certificatePair tree34 tree43
  let tree45 : CertifiedTree := certificateChild true tree40
  let tree46 : CertifiedTree := certificateChild true tree39
  let tree47 : CertifiedTree := certificatePair tree45 tree46
  let tree48 : CertifiedTree := certificatePair tree44 tree47
  let tree49 : CertifiedTree := certificatePair tree30 tree48
  let tree50 : CertifiedTree := certificateChild true tree38
  let tree51 : CertifiedTree := certificateChild false tree50
  let tree52 : CertifiedTree := certificateChild false tree51
  let tree53 : CertifiedTree := certificateChild true tree51
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificatePair tree52 tree54
  let tree56 : CertifiedTree := certificateChild true tree53
  let tree57 : CertifiedTree := certificateChild true tree50
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificateChild true tree57
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificatePair tree58 tree60
  let tree62 : CertifiedTree := certificatePair tree56 tree61
  let tree63 : CertifiedTree := certificatePair tree55 tree62
  let tree64 : CertifiedTree := certificateChild true tree59
  let tree65 : CertifiedTree := ⟨certM5D9p5bW150, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w150⟩
  let tree66 : CertifiedTree := certificateChild false tree65
  let tree67 : CertifiedTree := certificateChild false tree66
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificatePair tree64 tree69
  let tree71 : CertifiedTree := certificateChild true tree68
  let tree72 : CertifiedTree := certificateChild true tree67
  let tree73 : CertifiedTree := certificateChild false tree72
  let tree74 : CertifiedTree := certificateChild true tree72
  let tree75 : CertifiedTree := certificateChild false tree74
  let tree76 : CertifiedTree := certificatePair tree73 tree75
  let tree77 : CertifiedTree := certificatePair tree71 tree76
  let tree78 : CertifiedTree := certificatePair tree70 tree77
  let tree79 : CertifiedTree := certificatePair tree63 tree78
  let tree80 : CertifiedTree := certificateChild true tree74
  let tree81 : CertifiedTree := certificateChild true tree66
  let tree82 : CertifiedTree := certificateChild false tree81
  let tree83 : CertifiedTree := certificateChild false tree82
  let tree84 : CertifiedTree := certificatePair tree80 tree83
  let tree85 : CertifiedTree := certificateChild true tree82
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificateChild true tree85
  let tree88 : CertifiedTree := certificateChild true tree81
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificatePair tree87 tree89
  let tree91 : CertifiedTree := certificatePair tree86 tree90
  let tree92 : CertifiedTree := certificatePair tree84 tree91
  let tree93 : CertifiedTree := certificateChild true tree88
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificateChild true tree93
  let tree96 : CertifiedTree := certificateChild true tree65
  let tree97 : CertifiedTree := certificateChild false tree96
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificatePair tree95 tree99
  let tree101 : CertifiedTree := certificatePair tree94 tree100
  let tree102 : CertifiedTree := certificateChild true tree98
  let tree103 : CertifiedTree := certificateChild true tree97
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild true tree103
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificatePair tree104 tree106
  let tree108 : CertifiedTree := certificatePair tree102 tree107
  let tree109 : CertifiedTree := certificatePair tree101 tree108
  let tree110 : CertifiedTree := certificatePair tree92 tree109
  let tree111 : CertifiedTree := certificatePair tree79 tree110
  let tree112 : CertifiedTree := certificatePair tree49 tree111
  let tree113 : CertifiedTree := certificateChild true tree105
  let tree114 : CertifiedTree := certificateChild true tree96
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificatePair tree113 tree116
  let tree118 : CertifiedTree := certificateChild true tree115
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificateChild true tree118
  let tree121 : CertifiedTree := certificateChild true tree114
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificatePair tree120 tree122
  let tree124 : CertifiedTree := certificatePair tree119 tree123
  let tree125 : CertifiedTree := certificatePair tree117 tree124
  let tree126 : CertifiedTree := certificateChild true tree121
  let tree127 : CertifiedTree := ⟨certM5D9p5bW151, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w151⟩
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificateChild false tree128
  let tree130 : CertifiedTree := certificateChild false tree129
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificateChild false tree131
  let tree133 : CertifiedTree := certificateChild true tree131
  let tree134 : CertifiedTree := certificateChild true tree130
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificatePair tree133 tree135
  let tree137 : CertifiedTree := certificatePair tree132 tree136
  let tree138 : CertifiedTree := certificatePair tree126 tree137
  let tree139 : CertifiedTree := certificatePair tree125 tree138
  let tree140 : CertifiedTree := certificateChild true tree134
  let tree141 : CertifiedTree := certificateChild true tree129
  let tree142 : CertifiedTree := certificateChild false tree141
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificatePair tree140 tree143
  let tree145 : CertifiedTree := certificateChild true tree142
  let tree146 : CertifiedTree := certificateChild true tree141
  let tree147 : CertifiedTree := certificatePair tree145 tree146
  let tree148 : CertifiedTree := certificatePair tree144 tree147
  let tree149 : CertifiedTree := certificateChild true tree128
  let tree150 : CertifiedTree := certificateChild false tree149
  let tree151 : CertifiedTree := certificateChild false tree150
  let tree152 : CertifiedTree := certificateChild true tree150
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificateChild true tree152
  let tree155 : CertifiedTree := certificateChild true tree149
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificateChild false tree156
  let tree158 : CertifiedTree := certificatePair tree154 tree157
  let tree159 : CertifiedTree := certificatePair tree153 tree158
  let tree160 : CertifiedTree := certificatePair tree151 tree159
  let tree161 : CertifiedTree := certificatePair tree148 tree160
  let tree162 : CertifiedTree := certificatePair tree139 tree161
  let tree163 : CertifiedTree := certificateChild true tree156
  let tree164 : CertifiedTree := certificateChild true tree155
  let tree165 : CertifiedTree := certificateChild false tree164
  let tree166 : CertifiedTree := certificatePair tree163 tree165
  let tree167 : CertifiedTree := certificateChild true tree164
  let tree168 : CertifiedTree := certificateChild true tree127
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificateChild false tree169
  let tree171 : CertifiedTree := certificateChild false tree170
  let tree172 : CertifiedTree := certificatePair tree167 tree171
  let tree173 : CertifiedTree := certificatePair tree166 tree172
  let tree174 : CertifiedTree := certificateChild true tree170
  let tree175 : CertifiedTree := certificateChild true tree169
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificateChild true tree176
  let tree179 : CertifiedTree := certificateChild true tree175
  let tree180 : CertifiedTree := certificateChild false tree179
  let tree181 : CertifiedTree := certificatePair tree178 tree180
  let tree182 : CertifiedTree := certificatePair tree177 tree181
  let tree183 : CertifiedTree := certificatePair tree174 tree182
  let tree184 : CertifiedTree := certificatePair tree173 tree183
  let tree185 : CertifiedTree := certificateChild true tree179
  let tree186 : CertifiedTree := certificateChild true tree168
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificateChild false tree187
  let tree189 : CertifiedTree := certificateChild false tree188
  let tree190 : CertifiedTree := certificatePair tree185 tree189
  let tree191 : CertifiedTree := certificateChild true tree188
  let tree192 : CertifiedTree := certificateChild true tree187
  let tree193 : CertifiedTree := certificatePair tree191 tree192
  let tree194 : CertifiedTree := certificatePair tree190 tree193
  let tree195 : CertifiedTree := certificateChild true tree186
  let tree196 : CertifiedTree := certificateChild false tree195
  let tree197 : CertifiedTree := certificateChild false tree196
  let tree198 : CertifiedTree := certificateChild true tree196
  let tree199 : CertifiedTree := certificateChild true tree195
  let tree200 : CertifiedTree := certificateChild false tree199
  let tree201 : CertifiedTree := certificatePair tree198 tree200
  let tree202 : CertifiedTree := certificatePair tree197 tree201
  let tree203 : CertifiedTree := certificateChild true tree199
  let tree204 : CertifiedTree := ⟨certM5D9p5bW152, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w152⟩
  let tree205 : CertifiedTree := certificateChild false tree204
  let tree206 : CertifiedTree := certificateChild false tree205
  let tree207 : CertifiedTree := certificateChild false tree206
  let tree208 : CertifiedTree := certificateChild false tree207
  let tree209 : CertifiedTree := certificatePair tree203 tree208
  let tree210 : CertifiedTree := certificatePair tree202 tree209
  let tree211 : CertifiedTree := certificatePair tree194 tree210
  let tree212 : CertifiedTree := certificatePair tree184 tree211
  let tree213 : CertifiedTree := certificatePair tree162 tree212
  let tree214 : CertifiedTree := certificatePair tree112 tree213
  have htree : certM5D9p5W55 = tree214.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree214.2

end PinwheelDensity.ExactRange.Cover
