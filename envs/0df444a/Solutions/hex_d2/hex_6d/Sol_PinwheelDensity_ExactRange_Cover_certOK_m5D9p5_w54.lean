-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5_w54
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:35:48.258777+00:00
-- url     : https://prove2.me/submissions/a5a1ed30-b079-4d45-88b3-1ac91a4d5955

import Theorems.hex_41.hex_77.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w146
import Theorems.hex_e8.hex_aa.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w147
import Theorems.hex_40.hex_a6.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w148
import Theorems.hex_58.hex_74.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p5b_w149
import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_04.hex_12.Def_PinwheelDensity_ExactRange_Cert_m5D9p5_w54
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
    btOK certM5D9p5W54 = true := by
  let tree0 : CertifiedTree := ⟨certM5D9p5bW146, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w146⟩
  let tree1 : CertifiedTree := certificateChild true tree0
  let tree2 : CertifiedTree := certificateChild false tree1
  let tree3 : CertifiedTree := certificateChild true tree2
  let tree4 : CertifiedTree := certificateChild true tree3
  let tree5 : CertifiedTree := certificateChild true tree4
  let tree6 : CertifiedTree := certificateChild true tree1
  let tree7 : CertifiedTree := certificateChild false tree6
  let tree8 : CertifiedTree := certificateChild false tree7
  let tree9 : CertifiedTree := certificatePair tree5 tree8
  let tree10 : CertifiedTree := certificateChild true tree7
  let tree11 : CertifiedTree := certificateChild false tree10
  let tree12 : CertifiedTree := certificateChild true tree10
  let tree13 : CertifiedTree := certificateChild true tree6
  let tree14 : CertifiedTree := certificateChild false tree13
  let tree15 : CertifiedTree := certificateChild false tree14
  let tree16 : CertifiedTree := certificatePair tree12 tree15
  let tree17 : CertifiedTree := certificatePair tree11 tree16
  let tree18 : CertifiedTree := certificatePair tree9 tree17
  let tree19 : CertifiedTree := certificateChild true tree14
  let tree20 : CertifiedTree := certificateChild true tree13
  let tree21 : CertifiedTree := certificateChild false tree20
  let tree22 : CertifiedTree := certificatePair tree19 tree21
  let tree23 : CertifiedTree := certificateChild true tree20
  let tree24 : CertifiedTree := ⟨certM5D9p5bW147, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w147⟩
  let tree25 : CertifiedTree := certificateChild false tree24
  let tree26 : CertifiedTree := certificateChild false tree25
  let tree27 : CertifiedTree := certificateChild false tree26
  let tree28 : CertifiedTree := certificateChild false tree27
  let tree29 : CertifiedTree := certificateChild true tree27
  let tree30 : CertifiedTree := certificateChild false tree29
  let tree31 : CertifiedTree := certificatePair tree28 tree30
  let tree32 : CertifiedTree := certificatePair tree23 tree31
  let tree33 : CertifiedTree := certificatePair tree22 tree32
  let tree34 : CertifiedTree := certificatePair tree18 tree33
  let tree35 : CertifiedTree := certificateChild true tree29
  let tree36 : CertifiedTree := certificateChild true tree26
  let tree37 : CertifiedTree := certificateChild false tree36
  let tree38 : CertifiedTree := certificatePair tree35 tree37
  let tree39 : CertifiedTree := certificateChild true tree36
  let tree40 : CertifiedTree := certificateChild false tree39
  let tree41 : CertifiedTree := certificateChild true tree39
  let tree42 : CertifiedTree := certificateChild true tree25
  let tree43 : CertifiedTree := certificateChild false tree42
  let tree44 : CertifiedTree := certificateChild false tree43
  let tree45 : CertifiedTree := certificatePair tree41 tree44
  let tree46 : CertifiedTree := certificatePair tree40 tree45
  let tree47 : CertifiedTree := certificatePair tree38 tree46
  let tree48 : CertifiedTree := certificateChild true tree43
  let tree49 : CertifiedTree := certificateChild true tree42
  let tree50 : CertifiedTree := certificatePair tree48 tree49
  let tree51 : CertifiedTree := certificatePair tree47 tree50
  let tree52 : CertifiedTree := certificatePair tree34 tree51
  let tree53 : CertifiedTree := certificateChild true tree24
  let tree54 : CertifiedTree := certificateChild false tree53
  let tree55 : CertifiedTree := certificateChild false tree54
  let tree56 : CertifiedTree := certificateChild false tree55
  let tree57 : CertifiedTree := certificateChild true tree55
  let tree58 : CertifiedTree := certificateChild false tree57
  let tree59 : CertifiedTree := certificatePair tree56 tree58
  let tree60 : CertifiedTree := certificateChild true tree57
  let tree61 : CertifiedTree := certificateChild true tree54
  let tree62 : CertifiedTree := certificateChild false tree61
  let tree63 : CertifiedTree := certificateChild true tree61
  let tree64 : CertifiedTree := certificateChild false tree63
  let tree65 : CertifiedTree := certificatePair tree62 tree64
  let tree66 : CertifiedTree := certificatePair tree60 tree65
  let tree67 : CertifiedTree := certificatePair tree59 tree66
  let tree68 : CertifiedTree := certificateChild true tree63
  let tree69 : CertifiedTree := certificateChild true tree53
  let tree70 : CertifiedTree := certificateChild false tree69
  let tree71 : CertifiedTree := certificateChild false tree70
  let tree72 : CertifiedTree := certificatePair tree68 tree71
  let tree73 : CertifiedTree := certificateChild true tree70
  let tree74 : CertifiedTree := certificateChild false tree73
  let tree75 : CertifiedTree := certificateChild true tree73
  let tree76 : CertifiedTree := certificateChild true tree69
  let tree77 : CertifiedTree := certificateChild false tree76
  let tree78 : CertifiedTree := certificatePair tree75 tree77
  let tree79 : CertifiedTree := certificatePair tree74 tree78
  let tree80 : CertifiedTree := certificatePair tree72 tree79
  let tree81 : CertifiedTree := certificatePair tree67 tree80
  let tree82 : CertifiedTree := certificateChild true tree76
  let tree83 : CertifiedTree := ⟨certM5D9p5bW148, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w148⟩
  let tree84 : CertifiedTree := certificateChild false tree83
  let tree85 : CertifiedTree := certificateChild false tree84
  let tree86 : CertifiedTree := certificateChild false tree85
  let tree87 : CertifiedTree := certificatePair tree82 tree86
  let tree88 : CertifiedTree := certificateChild true tree85
  let tree89 : CertifiedTree := certificateChild false tree88
  let tree90 : CertifiedTree := certificateChild true tree88
  let tree91 : CertifiedTree := certificateChild false tree90
  let tree92 : CertifiedTree := certificateChild true tree90
  let tree93 : CertifiedTree := certificateChild true tree84
  let tree94 : CertifiedTree := certificateChild false tree93
  let tree95 : CertifiedTree := certificateChild false tree94
  let tree96 : CertifiedTree := certificatePair tree92 tree95
  let tree97 : CertifiedTree := certificatePair tree91 tree96
  let tree98 : CertifiedTree := certificatePair tree89 tree97
  let tree99 : CertifiedTree := certificatePair tree87 tree98
  let tree100 : CertifiedTree := certificatePair tree81 tree99
  let tree101 : CertifiedTree := certificatePair tree52 tree100
  let tree102 : CertifiedTree := certificateChild true tree94
  let tree103 : CertifiedTree := certificateChild true tree93
  let tree104 : CertifiedTree := certificateChild false tree103
  let tree105 : CertifiedTree := certificateChild false tree104
  let tree106 : CertifiedTree := certificateChild true tree104
  let tree107 : CertifiedTree := certificateChild true tree103
  let tree108 : CertifiedTree := certificateChild false tree107
  let tree109 : CertifiedTree := certificatePair tree106 tree108
  let tree110 : CertifiedTree := certificatePair tree105 tree109
  let tree111 : CertifiedTree := certificatePair tree102 tree110
  let tree112 : CertifiedTree := certificateChild true tree107
  let tree113 : CertifiedTree := certificateChild true tree83
  let tree114 : CertifiedTree := certificateChild false tree113
  let tree115 : CertifiedTree := certificateChild false tree114
  let tree116 : CertifiedTree := certificateChild false tree115
  let tree117 : CertifiedTree := certificatePair tree112 tree116
  let tree118 : CertifiedTree := certificateChild true tree115
  let tree119 : CertifiedTree := certificateChild false tree118
  let tree120 : CertifiedTree := certificateChild true tree118
  let tree121 : CertifiedTree := certificateChild true tree114
  let tree122 : CertifiedTree := certificateChild false tree121
  let tree123 : CertifiedTree := certificateChild false tree122
  let tree124 : CertifiedTree := certificatePair tree120 tree123
  let tree125 : CertifiedTree := certificatePair tree119 tree124
  let tree126 : CertifiedTree := certificatePair tree117 tree125
  let tree127 : CertifiedTree := certificatePair tree111 tree126
  let tree128 : CertifiedTree := certificateChild true tree122
  let tree129 : CertifiedTree := certificateChild true tree121
  let tree130 : CertifiedTree := certificateChild false tree129
  let tree131 : CertifiedTree := certificatePair tree128 tree130
  let tree132 : CertifiedTree := certificateChild true tree129
  let tree133 : CertifiedTree := certificateChild true tree113
  let tree134 : CertifiedTree := certificateChild false tree133
  let tree135 : CertifiedTree := certificateChild false tree134
  let tree136 : CertifiedTree := certificatePair tree132 tree135
  let tree137 : CertifiedTree := certificatePair tree131 tree136
  let tree138 : CertifiedTree := certificateChild true tree134
  let tree139 : CertifiedTree := certificateChild true tree133
  let tree140 : CertifiedTree := certificateChild false tree139
  let tree141 : CertifiedTree := certificateChild false tree140
  let tree142 : CertifiedTree := certificateChild true tree140
  let tree143 : CertifiedTree := certificateChild true tree139
  let tree144 : CertifiedTree := certificateChild false tree143
  let tree145 : CertifiedTree := certificatePair tree142 tree144
  let tree146 : CertifiedTree := certificatePair tree141 tree145
  let tree147 : CertifiedTree := certificatePair tree138 tree146
  let tree148 : CertifiedTree := certificatePair tree137 tree147
  let tree149 : CertifiedTree := certificatePair tree127 tree148
  let tree150 : CertifiedTree := certificateChild true tree143
  let tree151 : CertifiedTree := ⟨certM5D9p5bW149, _root_.PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w149⟩
  let tree152 : CertifiedTree := certificateChild false tree151
  let tree153 : CertifiedTree := certificateChild false tree152
  let tree154 : CertifiedTree := certificateChild false tree153
  let tree155 : CertifiedTree := certificateChild false tree154
  let tree156 : CertifiedTree := certificateChild false tree155
  let tree157 : CertifiedTree := certificatePair tree150 tree156
  let tree158 : CertifiedTree := certificateChild true tree155
  let tree159 : CertifiedTree := certificateChild true tree154
  let tree160 : CertifiedTree := certificateChild false tree159
  let tree161 : CertifiedTree := certificateChild true tree159
  let tree162 : CertifiedTree := certificateChild false tree161
  let tree163 : CertifiedTree := certificatePair tree160 tree162
  let tree164 : CertifiedTree := certificatePair tree158 tree163
  let tree165 : CertifiedTree := certificatePair tree157 tree164
  let tree166 : CertifiedTree := certificateChild true tree161
  let tree167 : CertifiedTree := certificateChild true tree153
  let tree168 : CertifiedTree := certificateChild false tree167
  let tree169 : CertifiedTree := certificateChild false tree168
  let tree170 : CertifiedTree := certificatePair tree166 tree169
  let tree171 : CertifiedTree := certificateChild true tree168
  let tree172 : CertifiedTree := certificateChild false tree171
  let tree173 : CertifiedTree := certificateChild true tree171
  let tree174 : CertifiedTree := certificateChild true tree167
  let tree175 : CertifiedTree := certificateChild false tree174
  let tree176 : CertifiedTree := certificatePair tree173 tree175
  let tree177 : CertifiedTree := certificatePair tree172 tree176
  let tree178 : CertifiedTree := certificatePair tree170 tree177
  let tree179 : CertifiedTree := certificatePair tree165 tree178
  let tree180 : CertifiedTree := certificateChild true tree174
  let tree181 : CertifiedTree := certificateChild true tree152
  let tree182 : CertifiedTree := certificateChild false tree181
  let tree183 : CertifiedTree := certificateChild false tree182
  let tree184 : CertifiedTree := certificateChild false tree183
  let tree185 : CertifiedTree := certificateChild true tree183
  let tree186 : CertifiedTree := certificateChild true tree182
  let tree187 : CertifiedTree := certificateChild false tree186
  let tree188 : CertifiedTree := certificatePair tree185 tree187
  let tree189 : CertifiedTree := certificatePair tree184 tree188
  let tree190 : CertifiedTree := certificatePair tree180 tree189
  let tree191 : CertifiedTree := certificateChild true tree186
  let tree192 : CertifiedTree := certificateChild true tree181
  let tree193 : CertifiedTree := certificateChild false tree192
  let tree194 : CertifiedTree := certificatePair tree191 tree193
  let tree195 : CertifiedTree := certificatePair tree190 tree194
  let tree196 : CertifiedTree := certificatePair tree179 tree195
  let tree197 : CertifiedTree := certificatePair tree149 tree196
  let tree198 : CertifiedTree := certificatePair tree101 tree197
  have htree : certM5D9p5W54 = tree198.1 := by rfl
  exact Eq.mpr (congrArg (fun t : BT => btOK t = true) htree) tree198.2

end PinwheelDensity.ExactRange.Cover
