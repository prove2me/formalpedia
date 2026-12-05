-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w31
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:27.386659+00:00
-- url     : https://prove2.me/submissions/fe624110-63b1-47b2-a153-634186992003

import Theorems.hex_47.hex_64.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w84
import Theorems.hex_67.hex_f8.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w85
import Theorems.hex_23.hex_5b.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w86
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_f4.hex_64.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w31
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
    btOK certM5D9p5W31 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW84, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w84⟩
  let tree1 : CertifiedTree := certificateChild false tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild false tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree3
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificatePair tree5 tree7
  let tree9 : CertifiedTree := certificateChild true tree6
  let tree10 : CertifiedTree := certificateChild true tree1
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild false tree11
  let tree13 : CertifiedTree := certificatePair tree9 tree12
  let tree14 : CertifiedTree := certificatePair tree8 tree13
  let tree15 : CertifiedTree := certificateChild true tree11
  let tree16 : CertifiedTree := certificateChild false tree15
  let tree17 : CertifiedTree := certificateChild true tree15
  let tree18 : CertifiedTree := certificateChild true tree10
  let tree19 : CertifiedTree := certificateChild false tree18
  let tree20 : CertifiedTree := certificateChild false tree19
  let tree21 : CertifiedTree := certificatePair tree17 tree20
  let tree22 : CertifiedTree := certificatePair tree16 tree21
  let tree23 : CertifiedTree := certificateChild true tree19
  let tree24 : CertifiedTree := certificateChild true tree18
  let tree25 : CertifiedTree := certificatePair tree23 tree24
  let tree26 : CertifiedTree := certificatePair tree22 tree25
  let tree27 : CertifiedTree := certificatePair tree14 tree26
  let tree28 : CertifiedTree := certificateChild true tree0
  let tree29 : CertifiedTree := certificateChild false tree28
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificateChild false tree30
  let tree32 : CertifiedTree := certificateChild false tree31
  let tree33 : CertifiedTree := certificateChild true tree31
  let tree34 : CertifiedTree := certificateChild true tree30
  let tree35 : CertifiedTree := certificateChild false tree34
  let tree36 : CertifiedTree := certificatePair tree33 tree35
  let tree37 : CertifiedTree := certificatePair tree32 tree36
  let tree38 : CertifiedTree := certificateChild true tree34
  let tree39 : CertifiedTree := certificateChild true tree29
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificatePair tree38 tree40
  let tree42 : CertifiedTree := certificatePair tree37 tree41
  let tree43 : CertifiedTree := certificateChild true tree39
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificateChild true tree43
  let tree46 : CertifiedTree := certificateChild true tree28
  let tree47 : CertifiedTree := certificateChild false tree46
  let tree48 : CertifiedTree := certificateChild false tree47
  let tree49 : CertifiedTree := certificateChild false tree48
  let tree50 : CertifiedTree := certificatePair tree45 tree49
  let tree51 : CertifiedTree := certificatePair tree44 tree50
  let tree52 : CertifiedTree := certificateChild true tree48
  let tree53 : CertifiedTree := certificateChild true tree47
  let tree54 : CertifiedTree := certificatePair tree52 tree53
  let tree55 : CertifiedTree := certificatePair tree51 tree54
  let tree56 : CertifiedTree := certificatePair tree42 tree55
  let tree57 : CertifiedTree := certificatePair tree27 tree56
  let tree58 : CertifiedTree := certificateChild true tree46
  let tree59 : CertifiedTree := certificateChild false tree58
  let tree60 : CertifiedTree := certificateChild false tree59
  let tree61 : CertifiedTree := certificateChild true tree59
  let tree62 : CertifiedTree := certificateChild true tree58
  let tree63 : CertifiedTree := certificateChild false tree62
  let tree64 : CertifiedTree := certificatePair tree61 tree63
  let tree65 : CertifiedTree := certificatePair tree60 tree64
  let tree66 : CertifiedTree := certificateChild true tree62
  let tree67 : CertifiedTree := ⟨certM5D9p5bW85, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w85⟩
  let tree68 : CertifiedTree := certificateChild false tree67
  let tree69 : CertifiedTree := certificateChild false tree68
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificatePair tree66 tree70
  let tree72 : CertifiedTree := certificatePair tree65 tree71
  let tree73 : CertifiedTree := certificateChild true tree69
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificateChild true tree73
  let tree76 : CertifiedTree := certificateChild true tree68
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificateChild false tree77
  let tree79 : CertifiedTree := certificatePair tree75 tree78
  let tree80 : CertifiedTree := certificatePair tree74 tree79
  let tree81 : CertifiedTree := certificateChild true tree77
  let tree82 : CertifiedTree := certificateChild true tree76
  let tree83 : CertifiedTree := certificateChild false tree82
  let tree84 : CertifiedTree := certificateChild true tree82
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificatePair tree83 tree85
  let tree87 : CertifiedTree := certificatePair tree81 tree86
  let tree88 : CertifiedTree := certificatePair tree80 tree87
  let tree89 : CertifiedTree := certificatePair tree72 tree88
  let tree90 : CertifiedTree := certificateChild true tree84
  let tree91 : CertifiedTree := certificateChild true tree67
  let tree92 : CertifiedTree := certificateChild false tree91
  let tree93 : CertifiedTree := certificateChild false tree92
  let tree94 : CertifiedTree := certificatePair tree90 tree93
  let tree95 : CertifiedTree := certificateChild true tree92
  let tree96 : CertifiedTree := certificatePair tree94 tree95
  let tree97 : CertifiedTree := certificateChild true tree91
  let tree98 : CertifiedTree := certificateChild false tree97
  let tree99 : CertifiedTree := certificateChild false tree98
  let tree100 : CertifiedTree := certificateChild true tree98
  let tree101 : CertifiedTree := certificateChild true tree97
  let tree102 : CertifiedTree := certificateChild false tree101
  let tree103 : CertifiedTree := certificatePair tree100 tree102
  let tree104 : CertifiedTree := certificatePair tree99 tree103
  let tree105 : CertifiedTree := certificateChild true tree101
  let tree106 : CertifiedTree := certificateChild false tree105
  let tree107 : CertifiedTree := certificateChild true tree105
  let tree108 : CertifiedTree := ⟨certM5D9p5bW86, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w86⟩
  let tree109 : CertifiedTree := certificateChild false tree108
  let tree110 : CertifiedTree := certificateChild false tree109
  let tree111 : CertifiedTree := certificateChild false tree110
  let tree112 : CertifiedTree := certificateChild false tree111
  let tree113 : CertifiedTree := certificateChild false tree112
  let tree114 : CertifiedTree := certificatePair tree107 tree113
  let tree115 : CertifiedTree := certificatePair tree106 tree114
  let tree116 : CertifiedTree := certificatePair tree104 tree115
  let tree117 : CertifiedTree := certificatePair tree96 tree116
  let tree118 : CertifiedTree := certificatePair tree89 tree117
  let tree119 : CertifiedTree := certificatePair tree57 tree118
  let tree120 : CertifiedTree := certificateChild true tree112
  let tree121 : CertifiedTree := certificateChild true tree111
  let tree122 : CertifiedTree := certificatePair tree120 tree121
  let tree123 : CertifiedTree := certificateChild true tree110
  let tree124 : CertifiedTree := certificatePair tree122 tree123
  let tree125 : CertifiedTree := certificateChild true tree109
  let tree126 : CertifiedTree := certificateChild false tree125
  let tree127 : CertifiedTree := certificateChild true tree125
  let tree128 : CertifiedTree := certificateChild false tree127
  let tree129 : CertifiedTree := certificateChild true tree127
  let tree130 : CertifiedTree := certificateChild false tree129
  let tree131 : CertifiedTree := certificateChild false tree130
  let tree132 : CertifiedTree := certificateChild true tree130
  let tree133 : CertifiedTree := certificateChild true tree129
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificatePair tree132 tree134
  let tree136 : CertifiedTree := certificatePair tree131 tree135
  let tree137 : CertifiedTree := certificatePair tree128 tree136
  let tree138 : CertifiedTree := certificatePair tree126 tree137
  let tree139 : CertifiedTree := certificatePair tree124 tree138
  let tree140 : CertifiedTree := certificateChild true tree133
  let tree141 : CertifiedTree := certificateChild true tree108
  let tree142 : CertifiedTree := certificateChild false tree141
  let tree143 : CertifiedTree := certificateChild false tree142
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificateChild false tree144
  let tree146 : CertifiedTree := certificateChild true tree144
  let tree147 : CertifiedTree := certificateChild false tree146
  let tree148 : CertifiedTree := certificatePair tree145 tree147
  let tree149 : CertifiedTree := certificatePair tree140 tree148
  let tree150 : CertifiedTree := certificateChild true tree146
  let tree151 : CertifiedTree := certificateChild true tree143
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild true tree151
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificatePair tree152 tree154
  let tree156 : CertifiedTree := certificatePair tree150 tree155
  let tree157 : CertifiedTree := certificatePair tree149 tree156
  let tree158 : CertifiedTree := certificateChild true tree153
  let tree159 : CertifiedTree := certificateChild true tree142
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificateChild false tree160
  let tree162 : CertifiedTree := certificateChild true tree160
  let tree163 : CertifiedTree := certificateChild false tree162
  let tree164 : CertifiedTree := certificatePair tree161 tree163
  let tree165 : CertifiedTree := certificatePair tree158 tree164
  let tree166 : CertifiedTree := certificateChild true tree162
  let tree167 : CertifiedTree := certificateChild true tree159
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificatePair tree166 tree168
  let tree170 : CertifiedTree := certificatePair tree165 tree169
  let tree171 : CertifiedTree := certificatePair tree157 tree170
  let tree172 : CertifiedTree := certificateChild true tree167
  let tree173 : CertifiedTree := certificateChild false tree172
  let tree174 : CertifiedTree := certificateChild true tree172
  let tree175 : CertifiedTree := certificateChild true tree141
  let tree176 : CertifiedTree := certificateChild false tree175
  let tree177 : CertifiedTree := certificateChild false tree176
  let tree178 : CertifiedTree := certificateChild false tree177
  let tree179 : CertifiedTree := certificatePair tree174 tree178
  let tree180 : CertifiedTree := certificatePair tree173 tree179
  let tree181 : CertifiedTree := certificateChild true tree177
  let tree182 : CertifiedTree := certificateChild false tree181
  let tree183 : CertifiedTree := certificateChild true tree181
  let tree184 : CertifiedTree := certificateChild true tree176
  let tree185 : CertifiedTree := certificateChild false tree184
  let tree186 : CertifiedTree := certificatePair tree183 tree185
  let tree187 : CertifiedTree := certificatePair tree182 tree186
  let tree188 : CertifiedTree := certificatePair tree180 tree187
  let tree189 : CertifiedTree := certificateChild true tree184
  let tree190 : CertifiedTree := certificateChild false tree189
  let tree191 : CertifiedTree := certificateChild true tree189
  let tree192 : CertifiedTree := certificateChild true tree175
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificateChild false tree193
  let tree195 : CertifiedTree := certificatePair tree191 tree194
  let tree196 : CertifiedTree := certificatePair tree190 tree195
  let tree197 : CertifiedTree := certificateChild true tree193
  let tree198 : CertifiedTree := certificateChild false tree197
  let tree199 : CertifiedTree := certificateChild true tree197
  let tree200 : CertifiedTree := certificateChild true tree192
  let tree201 : CertifiedTree := certificateChild false tree200
  let tree202 : CertifiedTree := certificateChild false tree201
  let tree203 : CertifiedTree := certificatePair tree199 tree202
  let tree204 : CertifiedTree := certificatePair tree198 tree203
  let tree205 : CertifiedTree := certificatePair tree196 tree204
  let tree206 : CertifiedTree := certificatePair tree188 tree205
  let tree207 : CertifiedTree := certificatePair tree171 tree206
  let tree208 : CertifiedTree := certificatePair tree139 tree207
  let tree209 : CertifiedTree := certificatePair tree119 tree208
  have htree : certM5D9p5W31 = tree209.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree209.2

end PinwheelDensity.ExactRange.Cover
